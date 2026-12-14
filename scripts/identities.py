#!/usr/bin/env python3
from pathlib import Path
f=Path("ResidueAtlas/Identities.lean")
ids=[
 ('10 22','4'),('7 8','- a^4 10'),('9 24','a 0'),('8 21','- a 24'),
 ('10 23','a 7'),('7 21','- b 23'),('9 25','b 3'),('3 6','- a e 9'),
 ('12^2 21','- a 0'),('12 18','- 0'),('12 20','24'),('10 20','- 16'),
 ('11 18','- a 9'),('11 19','- 7'),('11 21','15'),('10 19','- a 13'),
 ('12 17','- a 6'),('14 15','- a 3'),('9 22','- a b^2'),('27 4','- a^2 b^3'),
 ('28 3','- a^2 b e'),('31 0','- a^3 b^3')]
def term(s,mode):
 if s.startswith('- '):
  if mode=='w':return '-('+term(s[2:],mode)+')'
  return term(s[2:],mode)
 def factor(t):
  name,_,powr=t.partition('^')
  x={'a':'2','b':'3','e':'11'}.get(name)
  if mode=='w':v=x or 'shift w '+name
  else:v=f'χ {x}' if x else f'χ (shift w {name})'
  return v+(' ^ '+powr if powr else '')
 return ' * '.join(factor(t) for t in s.split())
s="""module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The eighteen propagation identities, the missing phase constraint and three continuations

The polynomial identities hold in arbitrary fields, including characteristics
in which some of the coefficients vanish. The proof makes no division.
-/
namespace ResidueAtlas
@[expose] public section
variable {F E : Type} [Field F] [Field E]

/-- A position in the quadratic algebraic window. -/
def shift (w : F) (j : ℕ) := w + j

/-- Root condition for the selected quadratic. -/
def Quadratic (w : F) := w^2 + 31*w + 216 = 0

/-- A character word with a specified constant prefix. -/
def Flat (χ : F →*₀ E) (w : F) (m : ℕ) (c : E) :=
  ∀ j : ℕ, j < m → χ (shift w j) = c

variable {w : F} {χ : F →*₀ E}

theorem even_character (hm : χ (-1) = 1) (x : F) : χ (-x) = χ x := by
  rw [← neg_one_mul,map_mul,hm,one_mul]

theorem identities (hw : Quadratic w) (hm : χ (-1) = 1) :
"""
for i,(l,r) in enumerate(ids,1):
 s+='    '+term(l,'u')+' = '+term(r,'u')+(' ∧\n' if i<len(ids) else ' := by\n')
s+='  unfold Quadratic at hw\n  refine ⟨'+','.join('?_ ' for _ in ids).replace(' ,',',').rstrip()+'⟩\n'
for i,(l,r) in enumerate(ids,1):
 s+=f'  · have h : {term(l,"w")} = {term(r,"w")} := by\n'
 s+='      unfold shift\n      push_cast\n      linear_combination '+('(w+14) * ' if i==9 else '')+'hw\n'
 opts='map_mul'
 if '^' in l+r:opts+=',map_pow'
 if '-' in r:opts+=',even_character hm'
 s+=f'    simpa only [{opts}] using congrArg χ h\n'
f.write_text(s+'\nend\nend ResidueAtlas\n')
