import OMAReductions.R_itp_courtade_kumar_R1
/- Adapted from OpenAI, github.com/openai/math @ 3344da59991ed94f9ba711217b29c1d760badfa6. Changes: combined modules and integrated LTS target.
Left to Solve full-target adaptation: my-other-github-account, open-math-agents PR 7944.
This version retains that proof body and adds the entropy-form bridge for reduction step H1.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

-- OAI.Combinatorics.GotsmanLinial.Model
section

namespace OAI

/-!
# Polynomial thresholds and average sensitivity

The Boolean cube encodes the sign cube `{−1,1}^n`:
`false` represents `−1` and `true` represents `1`. The public statement
quantifies directly over real multilinear polynomials and uses uniform counting
probability, the convention `sign(0) = 1`, and the exact constant `8`.

`GotsmanLinialStatement` is a proposition definition, not a proof of the bound.
-/

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

/-- The sign cube `{−1,1}^n`, with Boolean coordinates encoding the signs. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Interpret a Boolean cube coordinate as the corresponding real sign. -/
def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

/-- Reverse one coordinate of a cube vertex. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

/-- The threshold convention assigns `1` at zero. -/
noncomputable def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Vertices at which reversing coordinate `i` changes the function. -/
noncomputable def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flip i x)

/-- Sum of the uniform probabilities that a coordinate flip changes `f`. -/
noncomputable def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Every exponent in every supported monomial is at most one. -/
def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

/-- Evaluate a real polynomial at the signs represented by a cube vertex. -/
noncomputable def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

/-- The polynomial threshold function with the nonnegative-at-zero convention. -/
noncomputable def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

/-- The average-sensitivity bound for positive dimension and degree at most the dimension. -/
def GotsmanLinialStatement : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → d ≤ n →
    ∀ p : MvPolynomial (Fin n) ℝ,
      IsMultilinear p → p.totalDegree ≤ d →
        averageSensitivity (polynomialThreshold p) ≤ 8 * (d : ℝ) * Real.sqrt (n : ℝ)

end LeanBlast.GotsmanLinial

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Model
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

abbrev Cube (n : ℕ) := LeanBlast.GotsmanLinial.Cube n

def cubeAverage {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  (∑ x, g x) / (2 : ℝ) ^ n

def ell : ℝ := Real.log 2

def bitFlipKernel {n : ℕ} (ε : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, if x i = y i then 1 - ε else ε

def jointProbability {n : ℕ} (ε : ℝ) (f : Cube n → Bool) (b : Bool) (y : Cube n) : ℝ :=
  cubeAverage (fun x => if f x = b then bitFlipKernel ε x y else 0)

def functionMarginal {n : ℕ} (ε : ℝ) (f : Cube n → Bool) (b : Bool) : ℝ :=
  ∑ y, jointProbability ε f b y

def observationMarginal {n : ℕ} (ε : ℝ) (f : Cube n → Bool) (y : Cube n) : ℝ :=
  ∑ b : Bool, jointProbability ε f b y

def xlogx (t : ℝ) : ℝ := t * Real.log t

def binaryEntropy (ε : ℝ) : ℝ :=
  -(xlogx ε + xlogx (1 - ε)) / ell

def mutualInformation {n : ℕ} (ε : ℝ) (f : Cube n → Bool) : ℝ :=
  (∑ b : Bool, ∑ y : Cube n,
    if 0 < jointProbability ε f b y then
      jointProbability ε f b y *
        Real.log (jointProbability ε f b y /
          (functionMarginal ε f b * observationMarginal ε f y))
    else 0) / ell

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.Combinatorics.GotsmanLinial.Statement
section

namespace OAI

open scoped BigOperators

namespace LeanBlast.GotsmanLinial

@[simp] theorem flip_apply_same {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i x i = !(x i) := by
  simp [flip]

@[simp] theorem flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, h]

theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flip i) :=
  flip_flip i

theorem flip_bijective {n : ℕ} (i : Fin n) : Function.Bijective (flip i) :=
  (flip_involutive i).bijective

@[simp] theorem cubeCoord_flip_same {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord (flip i x) i = -cubeCoord x i := by
  cases hxi : x i <;> simp [cubeCoord, flip, hxi]

@[simp] theorem cubeCoord_sq {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCoord x i) ^ 2 = 1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

@[simp] theorem thresholdSign_zero : thresholdSign 0 = 1 := by
  simp [thresholdSign]

theorem thresholdSign_cases (t : ℝ) : thresholdSign t = 1 ∨ thresholdSign t = -1 := by
  unfold thresholdSign
  split <;> simp

@[simp] theorem thresholdSign_sq (t : ℝ) : thresholdSign t ^ 2 = 1 := by
  rcases thresholdSign_cases t with h | h <;> simp [h]

@[simp] theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

end LeanBlast.GotsmanLinial

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Basic
section

namespace OAI

noncomputable section

namespace LeanBlast.CourtadeKumar

def qS {n : ℕ} (u : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, if x i = y i then (1 + u) / 2 else (1 - u) / 2

def qB {n : ℕ} (u : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y, qS u x y * g y

abbrev flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  LeanBlast.GotsmanLinial.flip i x

def qo {n : ℕ} (i : Fin n) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  (g x - g (flip i x)) / 2

def psi (v : ℝ) : ℝ :=
  (1 + v) / 2 * Real.log (1 + v) + (1 - v) / 2 * Real.log (1 - v)

def entropy (v : ℝ) : ℝ := ell - psi v

def qD {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  cubeAverage (fun x => entropy (g x))

def qA {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  entropy (cubeAverage g) - qD g

def qF {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  1 - (cubeAverage g) ^ 2

def qO {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  ∑ i, cubeAverage (fun x => Real.artanh (g x) * qo i g x)

def qI {n : ℕ} (g : Cube n → ℝ) : Prop :=
  ∀ x, -1 < g x ∧ g x < 1

def qJ {n : ℕ} (g : Cube n → ℝ) : Prop :=
  ∀ x, g x = 1 ∨ g x = -1

def qR {n : ℕ} (g : Cube n → ℝ) : Prop :=
  ∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y

def qt {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℝ :=
  if f x then 1 else -1

def restrict {n : ℕ} (g : Cube (n + 1) → ℝ) (b : Bool) (x : Cube n) : ℝ :=
  g (Fin.cases b x)

def pairMean {n : ℕ} (g : Cube (n + 1) → ℝ) (x : Cube n) : ℝ :=
  (restrict g true x + restrict g false x) / 2

def qE {n : ℕ} (g : Cube (n + 1) → ℝ) (x : Cube n) : ℝ :=
  (restrict g true x - restrict g false x) / 2

def qC (a b : ℝ) : ℝ :=
  entropy a - (entropy (a + b) + entropy (a - b)) / 2

def qL (a b : ℝ) : ℝ :=
  b / 2 * (Real.artanh (a + b) - Real.artanh (a - b))

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.FiniteNoise
section

namespace OAI

open scoped BigOperators

noncomputable section

universe u

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

@[simp] theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n :=
  LeanBlast.GotsmanLinial.card_cube n

theorem qi                   (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity

@[simp] theorem cubeAverage_const (n : ℕ) (c : ℝ) :
    cubeAverage (fun _ : Cube n => c) = c := by
  simp [cubeAverage]

theorem cubeAverage_zeroDim (g : Cube 0 → ℝ) :
    cubeAverage g = g (fun _ => false) := by
  simp only [cubeAverage, pow_zero, div_one, Fintype.sum_unique]
  exact congrArg g (Subsingleton.elim _ _)

theorem zo (g h : Cube n → ℝ) :
    cubeAverage (fun x => g x + h x) = cubeAverage g + cubeAverage h := by
  simp [cubeAverage, Finset.sum_add_distrib, add_div]

theorem qp (g h : Cube n → ℝ) :
    cubeAverage (fun x => g x - h x) = cubeAverage g - cubeAverage h := by
  simp [cubeAverage, Finset.sum_sub_distrib, sub_div]

theorem cubeAverage_neg (g : Cube n → ℝ) :
    cubeAverage (fun x => -g x) = -cubeAverage g := by
  simp [cubeAverage, neg_div]

theorem cubeAverage_smul (c : ℝ) (g : Cube n → ℝ) :
    cubeAverage (fun x => c * g x) = c * cubeAverage g := by
  simp [cubeAverage, ← Finset.mul_sum, mul_div_assoc]

theorem cubeAverage_nonneg {g : Cube n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ cubeAverage g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (le_of_lt (qi n))

theorem cubeAverage_mono {g h : Cube n → ℝ} (hgh : ∀ x, g x ≤ h x) :
    cubeAverage g ≤ cubeAverage h := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hgh x)
    (le_of_lt (qi n))

theorem cubeAverage_strict_mono {g h : Cube n → ℝ} (hgh : ∀ x, g x ≤ h x)
    (hlt : ∃ x, g x < h x) : cubeAverage g < cubeAverage h := by
  apply (div_lt_div_iff_of_pos_right (qi n)).2
  apply Finset.sum_lt_sum (fun x _ => hgh x)
  obtain ⟨x, hx⟩ := hlt
  exact ⟨x, Finset.mem_univ x, hx⟩

theorem ze {g h : Cube n → ℝ} (hgh : ∀ x, g x < h x) :
    cubeAverage g < cubeAverage h := by
  exact cubeAverage_strict_mono (fun x => (hgh x).le) ⟨fun _ => false, hgh _⟩

theorem qI.cubeAverage {g : Cube n → ℝ} (hg : qI g) :
    -1 < cubeAverage g ∧ cubeAverage g < 1 := by
  constructor
  · simpa using ze (fun x => (hg x).1)
  · simpa using ze (fun x => (hg x).2)

theorem noiseKernel_symm (u : ℝ) (x y : Cube n) :
    qS          u x y = qS          u y x := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x i = y i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem noiseKernel_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (x y : Cube n) : 0 ≤ qS          u x y := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

theorem noiseKernel_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (x y : Cube n) : 0 < qS          u x y := by
  apply Finset.prod_pos
  intro i _
  split_ifs <;> linarith

theorem noiseKernel_row_sum (u : ℝ) (x : Cube n) :
    ∑ y, qS          u x y = 1 := by
  unfold qS
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if x i = b then (1 + u) / 2 else (1 - u) / 2)]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, if x i = b then (1 + u) / 2 else (1 - u) / 2) = 1 := by
    intro i
    cases x i <;> simp <;> ring
  simp_rw [hfactor]
  simp

theorem noiseKernel_col_sum (u : ℝ) (y : Cube n) :
    ∑ x, qS          u x y = 1 := by
  simp_rw [noiseKernel_symm u]
  exact noiseKernel_row_sum u y

theorem noiseKernel_split_coord (u : ℝ) (x y : Cube n) (i : Fin n) :
    qS u x y =
      (if x i = y i then (1 + u) / 2 else (1 - u) / 2) *
        ∏ j ∈ Finset.univ.erase i, if x j = y j then (1 + u) / 2 else (1 - u) / 2 := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

@[simp] theorem noiseOperator_const (u c : ℝ) (x : Cube n) :
    qB            u (fun _ => c) x = c := by
  rw [qB, ← Finset.sum_mul, noiseKernel_row_sum, one_mul]

theorem noiseOperator_add (u : ℝ) (g h : Cube n → ℝ) (x : Cube n) :
    qB            u (fun y => g y + h y) x = qB            u g x + qB            u h x := by
  simp [qB, mul_add, Finset.sum_add_distrib]

theorem noiseOperator_sub (u : ℝ) (g h : Cube n → ℝ) (x : Cube n) :
    qB            u (fun y => g y - h y) x = qB            u g x - qB            u h x := by
  simp [qB, mul_sub, Finset.sum_sub_distrib]

theorem noiseOperator_smul (u c : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    qB            u (fun y => c * g y) x = c * qB            u g x := by
  simp [qB, Finset.mul_sum, mul_left_comm]

theorem zB (u : ℝ) (g : Cube n → ℝ) :
    cubeAverage (qB            u g) = cubeAverage g := by
  unfold cubeAverage qB
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, noiseKernel_col_sum, one_mul]

@[simp] theorem noiseKernel_zero (x y : Cube n) :
    qS          0 x y = 1 / (2 : ℝ) ^ n := by
  simp [qS, one_div]

@[simp] theorem noiseOperator_zero_correlation (g : Cube n → ℝ) (x : Cube n) :
    qB            0 g x = cubeAverage g := by
  simp only [qB, noiseKernel_zero, ← Finset.mul_sum]
  unfold cubeAverage
  ring

@[simp] theorem noiseKernel_one (x y : Cube n) :
    qS          1 x y = if x = y then 1 else 0 := by
  simp only [qS, add_self_div_two, sub_self, zero_div]
  rw [Fintype.prod_boole]
  simp only [← funext_iff]

@[simp] theorem noiseOperator_one (g : Cube n → ℝ) (x : Cube n) :
    qB            1 g x = g x := by
  simp [qB]

theorem noiseOperator_mono {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {g h : Cube n → ℝ} (hgh : ∀ y, g y ≤ h y) (x : Cube n) :
    qB            u g x ≤ qB            u h x := by
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hgh y) (noiseKernel_nonneg hu0 hu1 x y)

theorem noiseOperator_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {g : Cube n → ℝ} (hg : ∀ y, -1 ≤ g y ∧ g y ≤ 1) (x : Cube n) :
    -1 ≤ qB            u g x ∧ qB            u g x ≤ 1 := by
  constructor
  · simpa using noiseOperator_mono hu0 hu1 (fun y => (hg y).1) x
  · simpa using noiseOperator_mono hu0 hu1 (fun y => (hg y).2) x

theorem noiseOperator_strict_mono {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {g h : Cube n → ℝ} (hgh : ∀ y, g y ≤ h y) (hlt : ∃ y, g y < h y) (x : Cube n) :
    qB            u g x < qB            u h x := by
  apply Finset.sum_lt_sum
  · intro y _
    exact mul_le_mul_of_nonneg_left (hgh y) (le_of_lt (noiseKernel_pos hu0 hu1 x y))
  · obtain ⟨y, hy⟩ := hlt
    exact ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_left hy (noiseKernel_pos hu0 hu1 x y)⟩

theorem exists_signs_of_nonconstant {g : Cube n → ℝ} (hg : qJ g)
    (hne : ∃ x y, g x ≠ g y) : (∃ x, g x = 1) ∧ (∃ y, g y = -1) := by
  obtain ⟨x, y, hxy⟩ := hne
  rcases hg x with hx | hx <;> rcases hg y with hy | hy
  · exact False.elim (hxy (hx.trans hy.symm))
  · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
  · exact False.elim (hxy (hx.trans hy.symm))

theorem noiseOperator_isInterior_of_exists_signs {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {g : Cube n → ℝ} (hg : qJ g)
    (hpos : ∃ x, g x = 1) (hneg : ∃ y, g y = -1) :
    qI         (qB            u g) := by
  have hb : ∀ y, -1 ≤ g y ∧ g y ≤ 1 := by
    intro y
    rcases hg y with h | h <;> rw [h] <;> norm_num
  intro x
  constructor
  · have hs : ∃ y, (-1 : ℝ) < g y := by
      obtain ⟨y, hy⟩ := hpos
      exact ⟨y, by rw [hy]; norm_num⟩
    simpa using noiseOperator_strict_mono hu0 hu1 (fun y => (hb y).1) hs x
  · have hs : ∃ y, g y < (1 : ℝ) := by
      obtain ⟨y, hy⟩ := hneg
      exact ⟨y, by rw [hy]; norm_num⟩
    simpa using noiseOperator_strict_mono hu0 hu1 (fun y => (hb y).2) hs x

theorem noiseOperator_isInterior {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {g : Cube n → ℝ} (hg : qJ g) (hne : ∃ x y, g x ≠ g y) :
    qI         (qB            u g) := by
  obtain ⟨hp, hn⟩ := exists_signs_of_nonconstant hg hne
  exact noiseOperator_isInterior_of_exists_signs hu0 hu1 hg hp hn

theorem qf {g : Cube n → ℝ}
    (hg : qJ g) (hne : ∃ x y, g x ≠ g y) :
    -1 < cubeAverage g ∧ cubeAverage g < 1 := by
  simpa using noiseOperator_isInterior (u := 0) (by norm_num) (by norm_num) hg hne
    (fun _ => false)

theorem meanVariance_pos_of_signValued_nonconstant {g : Cube n → ℝ}
    (hg : qJ           g) (hne : ∃ x y, g x ≠ g y) : 0 < qF           g := by
  obtain ⟨hlo, hhi⟩ := qf hg hne
  unfold qF
  nlinarith [sq_nonneg (cubeAverage g), mul_pos (by linarith : 0 < 1 - cubeAverage g)
    (by linarith : 0 < 1 + cubeAverage g)]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Statement
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

@[simp] theorem xlogx_zero : xlogx 0 = 0 := by simp [xlogx]

@[simp] theorem binaryEntropy_zero : binaryEntropy            0 = 0 := by
  simp [binaryEntropy, xlogx]

@[simp] theorem binaryEntropy_one : binaryEntropy            1 = 0 := by
  simp [binaryEntropy, xlogx]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.EntropyScalars
section

namespace OAI

noncomputable section

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

theorem ell_pos : 0 < ell := Real.log_pos (by norm_num)

@[simp] theorem psi_zero : psi 0 = 0 := by norm_num [psi]
@[simp] theorem psi_one : psi 1 = ell := by norm_num [psi, ell]

@[simp] theorem psi_neg (v : ℝ) : psi (-v) = psi v := by
  simp only [psi, sub_eq_add_neg, neg_neg]
  ring

@[simp] theorem psi_neg_one : psi (-1) = ell := by rw [psi_neg, psi_one]

@[simp] theorem entropy_zero : entropy 0 = ell := by simp [entropy]
@[simp] theorem entropy_one : entropy 1 = 0 := by simp [entropy]
@[simp] theorem entropy_neg (v : ℝ) : entropy (-v) = entropy v := by simp [entropy]
@[simp] theorem entropy_neg_one : entropy (-1) = 0 := by simp

theorem qW (v : ℝ) :
    entropy v = Real.binEntropy ((1 + v) / 2) := by
  have hs (t : ℝ) : Real.negMulLog (t / 2) =
      -(t / 2) * Real.log t + (t / 2) * ell := by
    calc
      _ = (2 : ℝ)⁻¹ * Real.negMulLog t + t * Real.negMulLog ((2 : ℝ)⁻¹) := by
        simpa [div_eq_mul_inv] using Real.negMulLog_mul t ((2 : ℝ)⁻¹)
      _ = _ := by simp [Real.negMulLog, ell, Real.log_inv]; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show 1 - (1 + v) / 2 = (1 - v) / 2 by ring, hs, hs]
  unfold entropy psi
  ring

theorem continuous_entropy : Continuous entropy := by
  have h : entropy = fun v => Real.binEntropy ((1 + v) / 2) :=
    funext qW
  rw [h]
  fun_prop

theorem continuous_psi : Continuous psi := by
  have h : psi = fun v => ell - entropy v := by ext v; simp [entropy]
  rw [h]
  exact continuous_const.sub continuous_entropy

theorem psi_nonneg (v : ℝ) : 0 ≤ psi v := by
  have h := Real.binEntropy_le_log_two (p := (1 + v) / 2)
  rw [← qW] at h
  unfold entropy ell at *
  linarith

theorem entropy_le_ell (v : ℝ) : entropy v ≤ ell := by
  exact sub_le_self _ (psi_nonneg v)

theorem entropy_nonneg {v : ℝ} (hv : v ∈ Icc (-1) 1) : 0 ≤ entropy v := by
  rw [qW]
  exact Real.binEntropy_nonneg (by linarith [hv.1]) (by linarith [hv.2])

theorem entropy_pos {v : ℝ} (hv : v ∈ Ioo (-1) 1) : 0 < entropy v := by
  rw [qW]
  exact Real.binEntropy_pos (by linarith [hv.1]) (by linarith [hv.2])

theorem psi_lt_ell {v : ℝ} (hv : v ∈ Ioo (-1) 1) : psi v < ell := by
  have := entropy_pos hv
  unfold entropy at this
  linarith

theorem strictMonoOn_psi : StrictMonoOn psi (Icc 0 1) := by
  intro x hx y hy hxy
  have h := Real.binEntropy_strictAntiOn
    (show (1 + x) / 2 ∈ Icc ((2 : ℝ)⁻¹) 1 by constructor <;> linarith [hx.1, hx.2])
    (show (1 + y) / 2 ∈ Icc ((2 : ℝ)⁻¹) 1 by constructor <;> linarith [hy.1, hy.2])
    (show (1 + x) / 2 < (1 + y) / 2 by linarith)
  rw [← qW, ← qW] at h
  unfold entropy at h
  linarith

theorem concaveOn_entropy : ConcaveOn ℝ (Icc (-1) 1) entropy := by
  refine ⟨convex_Icc (-1) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (1 + x) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hy' : (1 + y) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hy.1, hy.2]
  have h := Real.strictConcave_binEntropy.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [qW, qW, qW]
  convert! h using 1
  congr 1
  nlinarith

theorem convexOn_psi : ConvexOn ℝ (Icc (-1) 1) psi := by
  have h := concaveOn_entropy.neg.add (convexOn_const ell (convex_Icc (-1 : ℝ) 1))
  convert! h using 1
  ext v
  simp [entropy]

theorem zV {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    Real.artanh v = (Real.log (1 + v) - Real.log (1 - v)) / 2 := by
  rw [Real.artanh_eq_half_log ⟨hv.1.le, hv.2.le⟩,
    Real.log_div (by linarith [hv.1]) (by linarith [hv.2])]
  ring

theorem hasDerivAt_psi {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt psi (Real.artanh v) v := by
  have hp : 1 + v ≠ 0 := by linarith [hv.1]
  have hm : 1 - v ≠ 0 := by linarith [hv.2]
  have h1 := ((Real.hasDerivAt_mul_log hp).comp v
    ((hasDerivAt_id v).const_add 1)).div_const 2
  have h2 := ((Real.hasDerivAt_mul_log hm).comp v
    ((hasDerivAt_id v).const_sub 1)).div_const 2
  convert! h1.add h2 using 1
  · ext u
    dsimp [psi]
    ring
  · rw [zV hv]
    ring

theorem hasDerivAt_entropy {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt entropy (-Real.artanh v) v := by
  exact (hasDerivAt_psi hv).const_sub ell

theorem qh {v : ℝ} (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - v ^ 2)) v := by
  have hp : 1 + v ≠ 0 := by linarith [hv.1]
  have hm : 1 - v ≠ 0 := by linarith [hv.2]
  have hq : 1 - v ^ 2 ≠ 0 := by
    have hp' : 0 < 1 + v := by linarith [hv.1]
    have hm' : 0 < 1 - v := by linarith [hv.2]
    nlinarith [mul_pos hp' hm']
  have h := ((((hasDerivAt_id v).const_add 1).log hp).sub
    (((hasDerivAt_id v).const_sub 1).log hm)).div_const 2
  have he : Real.artanh =ᶠ[𝓝 v]
      (fun u => (Real.log (1 + u) - Real.log (1 - u)) / 2) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
    exact zV hu
  apply (h.congr_of_eventuallyEq he).congr_deriv
  change (1 / (1 + v) - -1 / (1 - v)) / 2 = 1 / (1 - v ^ 2)
  field_simp [hp, hm, hq]
  ring

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.FiniteInformation
section

namespace OAI

noncomputable section

open scoped BigOperators

universe u v

namespace LeanBlast.CourtadeKumar

theorem xlogx_mul (a b : ℝ) :
    xlogx (a * b) = a * xlogx b + b * xlogx a := by
  by_cases ha : a = 0
  · simp [ha, xlogx]
  by_cases hb : b = 0
  · simp [hb, xlogx]
  simp only [xlogx, Real.log_mul ha hb]
  ring

theorem finite_kl_eq_entropy_sums {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (j : A → B → ℝ) (hj : ∀ a b, 0 ≤ j a b) :
    (∑ a : A, ∑ b : B,
      if 0 < j a b then j a b * Real.log
        (j a b / ((∑ z : B, j a z) * (∑ z : A, j z b))) else 0) =
      (∑ a : A, ∑ b : B, xlogx (j a b)) -
        (∑ a : A, xlogx (∑ b : B, j a b)) -
        (∑ b : B, xlogx (∑ a : A, j a b)) := by
  classical
  have hterm (a : A) (b : B) :
      (if 0 < j a b then j a b * Real.log
        (j a b / ((∑ z : B, j a z) * (∑ z : A, j z b))) else 0) =
      xlogx (j a b) - j a b * Real.log (∑ z : B, j a z) -
        j a b * Real.log (∑ z : A, j z b) := by
    by_cases hp : 0 < j a b
    · have hr : 0 < ∑ z : B, j a z := lt_of_lt_of_le hp
        (Finset.single_le_sum (fun z _ => hj a z) (Finset.mem_univ b))
      have hc : 0 < ∑ z : A, j z b := lt_of_lt_of_le hp
        (Finset.single_le_sum (fun z _ => hj z b) (Finset.mem_univ a))
      rw [if_pos hp, Real.log_div (ne_of_gt hp) (ne_of_gt (mul_pos hr hc)),
        Real.log_mul (ne_of_gt hr) (ne_of_gt hc)]
      unfold xlogx
      ring
    · have hz : j a b = 0 := le_antisymm (le_of_not_gt hp) (hj a b)
      simp [hz, xlogx]
  have hrow : (∑ a : A, ∑ b : B, j a b * Real.log (∑ z : B, j a z)) =
      ∑ a : A, xlogx (∑ b : B, j a b) := by
    simp only [xlogx, Finset.sum_mul]
  have hcol : (∑ a : A, ∑ b : B, j a b * Real.log (∑ z : A, j z b)) =
      ∑ b : B, xlogx (∑ a : A, j a b) := by
    rw [Finset.sum_comm]
    simp only [xlogx, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hrow, hcol]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.FiniteDistribution
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

def qZ (v : ℝ) (b : Bool) : ℝ :=
  if b then (1 + v) / 2 else (1 - v) / 2

theorem sum_signProbability (v : ℝ) : (∑ b : Bool, qZ              v b) = 1 := by
  simp only [Fintype.sum_bool, qZ, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem signProbability_signEncoding (f : Cube n → Bool) (x : Cube n) (b : Bool) :
    qZ              (qt           f x) b = if f x = b then 1 else 0 := by
  cases b <;> cases hfx : f x <;> simp [qZ, qt, hfx]

theorem noiseOperator_signProbability (u : ℝ) (g : Cube n → ℝ) (b : Bool) (x : Cube n) :
    qB u (fun y => qZ (g y) b) x =
      qZ              (qB            u g x) b := by
  cases b
  · change qB u (fun y => (1 - g y) / 2) x = (1 - qB u g x) / 2
    have hfun : (fun y => (1 - g y) / 2) = (fun y => (1 / 2 : ℝ) * (1 - g y)) := by
      funext y
      ring
    rw [hfun, noiseOperator_smul, noiseOperator_sub, noiseOperator_const]
    ring
  · change qB u (fun y => (1 + g y) / 2) x = (1 + qB u g x) / 2
    have hfun : (fun y => (1 + g y) / 2) = (fun y => (1 / 2 : ℝ) * (1 + g y)) := by
      funext y
      ring
    rw [hfun, noiseOperator_smul, noiseOperator_add, noiseOperator_const]
    ring

theorem cubeAverage_signProbability (g : Cube n → ℝ) (b : Bool) :
    cubeAverage (fun x => qZ              (g x) b) = qZ              (cubeAverage g) b := by
  cases b
  · change cubeAverage (fun y => (1 - g y) / 2) = (1 - cubeAverage g) / 2
    have hfun : (fun y => (1 - g y) / 2) = (fun y => (1 / 2 : ℝ) * (1 - g y)) := by
      funext y
      ring
    rw [hfun, cubeAverage_smul, qp, cubeAverage_const]
    ring
  · change cubeAverage (fun y => (1 + g y) / 2) = (1 + cubeAverage g) / 2
    have hfun : (fun y => (1 + g y) / 2) = (fun y => (1 / 2 : ℝ) * (1 + g y)) := by
      funext y
      ring
    rw [hfun, cubeAverage_smul, zo, cubeAverage_const]
    ring

theorem bitFlipKernel_eq_noiseKernel (ε : ℝ) (x y : Cube n) :
    bitFlipKernel ε x y = qS          (1 - 2 * ε) x y := by
  unfold bitFlipKernel qS
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> ring

theorem bitFlipKernel_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ (1 : ℝ) / 2)
    (x y : Cube n) : 0 ≤ bitFlipKernel ε x y := by
  rw [bitFlipKernel_eq_noiseKernel]
  exact noiseKernel_nonneg (by linarith) (by linarith) x y

theorem zd (ε : ℝ) (f : Cube n → Bool) (b : Bool) (y : Cube n) :
    jointProbability ε f b y =
      qZ              (qB            (1 - 2 * ε) (qt           f) y) b / (2 : ℝ) ^ n := by
  have hterm (x : Cube n) :
      (if f x = b then bitFlipKernel ε x y else 0) =
        qS          (1 - 2 * ε) y x * qZ              (qt           f x) b := by
    rw [signProbability_signEncoding]
    by_cases h : f x = b
    · simp only [h, ite_true, mul_one, bitFlipKernel_eq_noiseKernel]
      exact noiseKernel_symm _ x y
    · simp [h]
  unfold jointProbability cubeAverage
  simp_rw [hterm]
  change qB (1 - 2 * ε) (fun x => qZ (qt f x) b) y /
    (2 : ℝ) ^ n = _
  rw [noiseOperator_signProbability]

theorem functionMarginal_eq_signProbability (ε : ℝ) (f : Cube n → Bool) (b : Bool) :
    functionMarginal               ε f b = qZ              (cubeAverage (qt           f)) b := by
  unfold functionMarginal
  simp_rw [zd]
  rw [← Finset.sum_div]
  change cubeAverage (fun y => qZ (qB (1 - 2 * ε) (qt f) y) b) = _
  rw [cubeAverage_signProbability, zB]

theorem observationMarginal_eq_uniform (ε : ℝ) (f : Cube n → Bool) (y : Cube n) :
    observationMarginal                  ε f y = 1 / (2 : ℝ) ^ n := by
  unfold observationMarginal
  simp_rw [zd]
  rw [← Finset.sum_div, sum_signProbability]

theorem jointProbability_nonneg (ε : ℝ) (f : Cube n → Bool)
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ (1 : ℝ) / 2) (b : Bool) (y : Cube n) :
    0 ≤ jointProbability               ε f b y := by
  apply cubeAverage_nonneg
  intro x
  split_ifs
  · exact bitFlipKernel_nonneg hε0 hεhalf x y
  · exact le_refl 0

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.InformationIdentity
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

theorem sum_xlogx_signProbability (v : ℝ) :
    (∑ b : Bool, xlogx (qZ              v b)) = -entropy v := by
  rw [qW]
  have hhalf : 1 - (1 + v) / 2 = (1 - v) / 2 := by ring
  simp only [Fintype.sum_bool, qZ, Bool.false_eq_true, ite_false, ite_true]
  rw [Real.binEntropy, hhalf]
  simp only [Real.log_inv, xlogx]
  ring

theorem binaryEntropy_eq_binEntropy (ε : ℝ) :
    binaryEntropy            ε = Real.binEntropy ε / ell := by
  unfold binaryEntropy xlogx Real.binEntropy
  simp only [Real.log_inv]
  ring

theorem one_sub_binaryEntropy_eq_psi (ε : ℝ) :
    1 - binaryEntropy            ε = psi (1 - 2 * ε) / ell := by
  rw [binaryEntropy_eq_binEntropy]
  have h := qW (1 - 2 * ε)
  rw [show (1 + (1 - 2 * ε)) / 2 = 1 - ε by ring, Real.binEntropy_one_sub] at h
  rw [← h]
  unfold entropy
  field_simp [ne_of_gt ell_pos]
  ring

theorem joint_xlogx_sum_bool (ε : ℝ) (f : Cube n → Bool) (y : Cube n) :
    (∑ b : Bool, xlogx (jointProbability ε f b y)) =
      xlogx (((2 : ℝ) ^ n)⁻¹) -
        entropy (qB            (1 - 2 * ε) (qt           f) y) / (2 : ℝ) ^ n := by
  simp_rw [zd, div_eq_mul_inv, xlogx_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_signProbability, sum_xlogx_signProbability]
  ring

theorem joint_xlogx_sum (ε : ℝ) (f : Cube n → Bool) :
    (∑ b : Bool, ∑ y : Cube n, xlogx (jointProbability ε f b y)) =
      (2 : ℝ) ^ n * xlogx (((2 : ℝ) ^ n)⁻¹) -
        qD             (qB            (1 - 2 * ε) (qt           f)) := by
  rw [Finset.sum_comm]
  simp_rw [joint_xlogx_sum_bool]
  simp [Finset.sum_sub_distrib, qD, cubeAverage, Finset.sum_div]

theorem functionMarginal_xlogx_sum (ε : ℝ) (f : Cube n → Bool) :
    (∑ b : Bool, xlogx (functionMarginal ε f b)) =
      -entropy (cubeAverage (qt           f)) := by
  simp_rw [functionMarginal_eq_signProbability]
  exact sum_xlogx_signProbability _

theorem observationMarginal_xlogx_sum (ε : ℝ) (f : Cube n → Bool) :
    (∑ y : Cube n, xlogx (observationMarginal ε f y)) =
      (2 : ℝ) ^ n * xlogx (((2 : ℝ) ^ n)⁻¹) := by
  simp [observationMarginal_eq_uniform, one_div]

theorem mutualInformation_eq_informationDeficit (ε : ℝ) (f : Cube n → Bool)
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ (1 : ℝ) / 2) :
    mutualInformation ε f =
      qA                 (qB            (1 - 2 * ε) (qt           f)) / ell := by
  unfold mutualInformation functionMarginal observationMarginal
  rw [finite_kl_eq_entropy_sums (jointProbability ε f)
    (jointProbability_nonneg ε f hε0 hεhalf)]
  change ((∑ b : Bool, ∑ y : Cube n, xlogx (jointProbability ε f b y)) -
    (∑ b : Bool, xlogx (functionMarginal ε f b)) -
    (∑ y : Cube n, xlogx (observationMarginal ε f y))) / ell = _
  rw [joint_xlogx_sum, functionMarginal_xlogx_sum, observationMarginal_xlogx_sum]
  unfold qA
  rw [zB]
  ring

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Attainment
section

namespace OAI

open scoped BigOperators

noncomputable section

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

theorem isSignValued_signEncoding (f : Cube n → Bool) : qJ           (qt           f) := by
  intro x
  cases hx : f x <;> simp [qt, hx]

@[simp] theorem entropyAverage_const (c : ℝ) :
    qD (fun _ : Cube n => c) = entropy c :=
  cubeAverage_const n (entropy c)

@[simp] theorem informationDeficit_const (c : ℝ) :
    qA                 (fun _ : Cube n => c) = 0 := by
  simp [qA]

@[simp] theorem informationDeficit_noise_const (u c : ℝ) :
    qA                 (qB            u (fun _ : Cube n => c)) = 0 := by
  have h : qB            u (fun _ : Cube n => c) = fun _ => c := by
    funext x
    exact noiseOperator_const u c x
  rw [h, informationDeficit_const]

@[simp] theorem informationDeficit_noise_zero (g : Cube n → ℝ) :
    qA                 (qB            0 g) = 0 := by
  have h : qB            0 g = fun _ => cubeAverage g := by
    funext x
    exact noiseOperator_zero_correlation g x
  rw [h, informationDeficit_const]

theorem informationDeficit_noise_one_le (g : Cube n → ℝ) (hg : qJ g) :
    qA                 (qB            1 g) ≤ psi 1 := by
  have hnoise : qB            1 g = g := by
    funext x
    exact noiseOperator_one g x
  have he : qD             g = 0 := by
    have hpoint : (fun x => entropy (g x)) = fun _ : Cube n => 0 := by
      funext x
      rcases hg x with h | h <;> simp [h]
    unfold qD
    rw [hpoint, cubeAverage_const]
  rw [hnoise, qA, he, sub_zero, psi_one]
  exact entropy_le_ell _

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Rearrangement
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

def setBit (i : Fin n) (b : Bool) (x : Cube n) : Cube n := Function.update x i b

@[simp] theorem setBit_apply_same (i : Fin n) (b : Bool) (x : Cube n) :
    setBit i b x i = b := Function.update_self _ _ _

@[simp] theorem setBit_self (i : Fin n) (x : Cube n) : setBit i (x i) x = x :=
  Function.update_eq_self _ _

@[simp] theorem setBit_setBit (i : Fin n) (a b : Bool) (x : Cube n) :
    setBit i b (setBit i a x) = setBit i b x := Function.update_idem _ _ _

def zf (i : Fin n) (F : Cube n → ℝ) : Prop :=
  ∀ x, F (setBit i false x) ≤ F (setBit i true x)

def qQ (i : Fin n) (F : Cube n → ℝ) (x : Cube n) : ℝ :=
  if x i then max (F (setBit i false x)) (F (setBit i true x))
  else min (F (setBit i false x)) (F (setBit i true x))

@[simp] theorem sortCoordinate_false (i : Fin n) (F : Cube n → ℝ) (x : Cube n) :
    qQ i F (setBit i false x) =
      min (F (setBit i false x)) (F (setBit i true x)) := by
  simp [qQ]

@[simp] theorem sortCoordinate_true (i : Fin n) (F : Cube n → ℝ) (x : Cube n) :
    qQ i F (setBit i true x) =
      max (F (setBit i false x)) (F (setBit i true x)) := by
  simp [qQ]

theorem sortCoordinate_signValued (i : Fin n) {F : Cube n → ℝ}
    (hF : qJ           F) : qJ           (qQ             i F) := by
  intro x
  rcases hF (setBit i false x) with h0 | h0 <;>
    rcases hF (setBit i true x) with h1 | h1 <;>
    cases hx : x i <;> simp [qQ, hx, h0, h1]

theorem sortCoordinate_increasingIn (i : Fin n) (F : Cube n → ℝ) :
    zf             i (qQ             i F) := by
  intro x
  simp only [sortCoordinate_false, sortCoordinate_true]
  exact min_le_max

theorem sortCoordinate_preserves_increasingIn (i j : Fin n) {F : Cube n → ℝ}
    (hF : zf             j F) : zf             j (qQ             i F) := by
  by_cases hij : i = j
  · subst j
    exact sortCoordinate_increasingIn i F
  · intro x
    have h0 := hF (setBit i false x)
    have h1 := hF (setBit i true x)
    simp only [qQ, setBit, Function.update_of_ne hij,
      Function.update_comm (Ne.symm hij)]
    cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact min_le_min h0 h1
    · exact max_le_max h0 h1

theorem increasingIn_setBit_mono {F : Cube n → ℝ} {i : Fin n}
    (hF : zf i F) (x : Cube n) (a b : Bool) (hab : a ≤ b) :
    F (setBit i a x) ≤ F (setBit i b x) := by
  cases a <;> cases b
  · exact le_rfl
  · exact hF x
  · exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hab)
  · exact le_rfl

theorem zt {F : Cube n → ℝ}
    (hF : ∀ i, zf             i F) : qR           F := by
  intro x y hxy
  let fill (s : Finset (Fin n)) : Cube n := fun i => if i ∈ s then y i else x i
  have hfill : ∀ s : Finset (Fin n), F x ≤ F (fill s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fill]
    | @insert i s hi ih =>
      have hstep : F (fill s) ≤ F (setBit i (y i) (fill s)) := by
        have horder : fill s i ≤ y i := by simp [fill, hi, hxy i]
        simpa only [setBit_self] using
          increasingIn_setBit_mono (hF i) (fill s) (fill s i) (y i) horder
      have heq : setBit i (y i) (fill s) = fill (insert i s) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [fill]
        · simp [setBit, fill, hji]
      exact ih.trans (heq ▸ hstep)
  simpa [fill] using hfill Finset.univ

theorem isIncreasing_increasingIn {F : Cube n → ℝ} (hF : qR F)
    (i : Fin n) : zf             i F := by
  intro x
  apply hF
  intro j
  by_cases hji : j = i
  · subst j; simp
  · simp [setBit, Function.update_of_ne hji]

theorem pair_sum_setBit (i : Fin n) (F : Cube n → ℝ) (x : Cube n) :
    F (setBit i false x) + F (setBit i true x) = F x + F (flip i x) := by
  have hself := setBit_self i x
  cases hx : x i
  · simpa [setBit, flip, LeanBlast.GotsmanLinial.flip, hx] using
      congrArg (fun z => F z + F (setBit i true x)) hself
  · simpa [setBit, flip, LeanBlast.GotsmanLinial.flip, hx, add_comm] using
      congrArg (fun z => F (setBit i false x) + F z) hself

theorem sum_comp_flip (i : Fin n) (F : Cube n → ℝ) :
    (∑ x, F (flip i x)) = ∑ x, F x := by
  exact Fintype.sum_bijective (flip i) (LeanBlast.GotsmanLinial.flip_bijective i) _ _
    (fun _ => rfl)

theorem sum_setBit_pair (i : Fin n) (F : Cube n → ℝ) :
    (∑ x, (F (setBit i false x) + F (setBit i true x))) = 2 * ∑ x, F x := by
  simp_rw [pair_sum_setBit]
  rw [Finset.sum_add_distrib, sum_comp_flip]
  ring

theorem cubeAverage_sortCoordinate (i : Fin n) (F : Cube n → ℝ) :
    cubeAverage (qQ             i F) = cubeAverage F := by
  have h : (∑ x, (qQ i F (setBit i false x) +
      qQ i F (setBit i true x))) =
      ∑ x, (F (setBit i false x) + F (setBit i true x)) := by
    simp only [sortCoordinate_false, sortCoordinate_true, min_add_max]
  rw [sum_setBit_pair, sum_setBit_pair] at h
  have hs : (∑ x, qQ             i F x) = ∑ x, F x := by linarith
  exact congrArg (fun z : ℝ => z / (2 : ℝ) ^ n) hs

def zQ (i : Fin n) (F : Cube n → ℝ) (x : Cube n) : ℝ :=
  (F (setBit i false x) + F (setBit i true x)) / 2

def qU (i : Fin n) (F : Cube n → ℝ) (x : Cube n) : ℝ :=
  (F (setBit i true x) - F (setBit i false x)) / 2

def qs (i : Fin n) (u : ℝ) (x y : Cube n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    if x j = y j then (1 + u) / 2 else (1 - u) / 2

def qG (i : Fin n) (u : ℝ) (F : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y, qs i u x y / 2 * F y

theorem coordinateOffKernel_setBit_left (i : Fin n) (u : ℝ) (x y : Cube n) (b : Bool) :
    qs                  i u (setBit i b x) y = qs                  i u x y := by
  apply Finset.prod_congr rfl
  intro j hj
  simp only [setBit, Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem coordinateOffKernel_setBit_right (i : Fin n) (u : ℝ) (x y : Cube n) (b : Bool) :
    qs                  i u x (setBit i b y) = qs                  i u x y := by
  apply Finset.prod_congr rfl
  intro j hj
  simp only [setBit, Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem noiseKernel_setBit_pair (i : Fin n) (u : ℝ) (x y : Cube n) (a b : Bool) :
    qS u (setBit i a x) (setBit i b y) =
      (if a = b then (1 + u) / 2 else (1 - u) / 2) * qs                  i u x y := by
  rw [noiseKernel_split_coord _ _ _ i]
  simp only [setBit_apply_same]
  change (if a = b then _ else _) *
    qs i u (setBit i a x) (setBit i b y) = _
  rw [coordinateOffKernel_setBit_left, coordinateOffKernel_setBit_right]

theorem coordinateOffKernel_nonneg (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (x y : Cube n) : 0 ≤ qs                  i u x y := by
  apply Finset.prod_nonneg
  intro j _
  split_ifs <;> linarith [hu.1, hu.2]

theorem coordinateOffNoise_add (i : Fin n) (u : ℝ) (F G : Cube n → ℝ) (x : Cube n) :
    qG i u (fun y => F y + G y) x =
      qG                 i u F x + qG                 i u G x := by
  simp only [qG, mul_add, Finset.sum_add_distrib]

theorem coordinateOffNoise_smul (i : Fin n) (u c : ℝ) (F : Cube n → ℝ) (x : Cube n) :
    qG                 i u (fun y => c * F y) x = c * qG                 i u F x := by
  simp only [qG, Finset.mul_sum, mul_left_comm]

theorem coordinateOffNoise_mono (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    {F G : Cube n → ℝ} (hFG : ∀ y, F y ≤ G y) (x : Cube n) :
    qG                 i u F x ≤ qG                 i u G x := by
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hFG y)
    (div_nonneg (coordinateOffKernel_nonneg i hu x y) (by norm_num))

theorem coordinateOffNoise_nonneg (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    {F : Cube n → ℝ} (hF : ∀ y, 0 ≤ F y) (x : Cube n) :
    0 ≤ qG                 i u F x := by
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (div_nonneg (coordinateOffKernel_nonneg i hu x y) (by norm_num)) (hF y)

theorem coordinateOffNoise_abs_bound (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (F : Cube n → ℝ) (x : Cube n) :
    -qG i u (fun y => |F y|) x ≤ qG i u F x ∧
      qG                 i u F x ≤ qG                 i u (fun y => |F y|) x := by
  constructor
  · have h := coordinateOffNoise_mono i hu (fun y => neg_abs_le (F y)) x
    have heq : qG i u (fun y => -|F y|) x =
        -qG                 i u (fun y => |F y|) x := by
      simp [qG]
    rw [heq] at h
    exact h
  · exact coordinateOffNoise_mono i hu (fun y => le_abs_self (F y)) x

theorem zR (i : Fin n) (u : ℝ) (F : Cube n → ℝ)
    (x : Cube n) (b : Bool) :
    qB u F (setBit i b x) =
      qG i u (zQ i F) x +
        (if b then u else -u) * qG                 i u (qU                       i F) x := by
  have h := sum_setBit_pair i (fun y => qS u (setBit i b x) y * F y)
  change _ = 2 * qB u F (setBit i b x) at h
  have heq : (∑ y, (qS u (setBit i b x) (setBit i false y) * F (setBit i false y) +
      qS u (setBit i b x) (setBit i true y) * F (setBit i true y))) =
      2 * qG i u (fun y => zQ i F y +
        (if b then u else -u) * qU                       i F y) x := by
    rw [qG, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [noiseKernel_setBit_pair, noiseKernel_setBit_pair]
    cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      zQ, qU] <;> ring
  rw [heq, coordinateOffNoise_add, coordinateOffNoise_smul] at h
  linarith

@[simp] theorem coordinatePairMean_sortCoordinate (i : Fin n) (F : Cube n → ℝ) :
    zQ                 i (qQ             i F) = zQ                 i F := by
  funext x
  simp only [zQ, sortCoordinate_false, sortCoordinate_true, min_add_max]

@[simp] theorem coordinatePairDifference_sortCoordinate (i : Fin n) (F : Cube n → ℝ) :
    qU i (qQ i F) =
      fun x => |qU                       i F x| := by
  funext x
  simp only [qU, sortCoordinate_false, sortCoordinate_true]
  rcases le_total (F (setBit i false x)) (F (setBit i true x)) with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (by norm_num))]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by norm_num))]
    ring

theorem isIncreasing_noiseOperator {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    {F : Cube n → ℝ} (hF : qR           F) : qR           (qB            u F) := by
  apply zt
  intro i x
  rw [zR, zR]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hb : 0 ≤ qG                 i u (qU                       i F) x := by
    apply coordinateOffNoise_nonneg i hu
    intro y
    exact div_nonneg (sub_nonneg.mpr (isIncreasing_increasingIn hF i y)) (by norm_num)
  nlinarith [mul_nonneg hu.1 hb]

theorem psi_symmetric_pair_mono (a b c : ℝ) (hc : 0 ≤ c)
    (hb : -c ≤ b ∧ b ≤ c)
    (hminus : a - c ∈ Set.Icc (-1 : ℝ) 1)
    (hplus : a + c ∈ Set.Icc (-1 : ℝ) 1) :
    psi (a + b) + psi (a - b) ≤ psi (a + c) + psi (a - c) := by
  by_cases hcz : c = 0
  · have hbz : b = 0 := by rcases hb with ⟨hl, hu⟩; simp only [hcz, neg_zero] at hl hu; linarith
    simp [hcz, hbz]
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
    let t : ℝ := (c + b) / (2 * c)
    let s : ℝ := (c - b) / (2 * c)
    have ht : 0 ≤ t := div_nonneg (by linarith [hb.1]) (by positivity)
    have hs : 0 ≤ s := div_nonneg (by linarith [hb.2]) (by positivity)
    have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
    have hst : s + t = 1 := by linarith
    have hr1 : t * (a + c) + s * (a - c) = a + b := by
      dsimp [t, s]; field_simp; ring
    have hr2 : s * (a + c) + t * (a - c) = a - b := by
      dsimp [t, s]; field_simp; ring
    have h1 := convexOn_psi.2 hplus hminus ht hs hts
    have h2 := convexOn_psi.2 hplus hminus hs ht hst
    simp only [smul_eq_mul, hr1] at h1
    simp only [smul_eq_mul, hr2] at h2
    calc
      psi (a + b) + psi (a - b) ≤
          (t * psi (a + c) + s * psi (a - c)) +
          (s * psi (a + c) + t * psi (a - c)) := add_le_add h1 h2
      _ = (t + s) * (psi (a + c) + psi (a - c)) := by ring
      _ = psi (a + c) + psi (a - c) := by rw [hts, one_mul]

private theorem rearrangement_sign_bounds {F : Cube n → ℝ} (hF : qJ F) :
    ∀ y, -1 ≤ F y ∧ F y ≤ 1 := by
  intro y
  rcases hF y with h | h <;> rw [h] <;> norm_num

theorem psi_noise_sortCoordinate_pair (i : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) {F : Cube n → ℝ} (hF : qJ F) (x : Cube n) :
    psi (qB u F (setBit i false x)) +
        psi (qB u F (setBit i true x)) ≤
      psi (qB u (qQ i F) (setBit i false x)) +
        psi (qB            u (qQ             i F) (setBit i true x)) := by
  let A := qG i u (zQ i F) x
  let B := u * qG i u (qU i F) x
  let C := u * qG i u (fun y => |qU i F y|) x
  have hc : 0 ≤ C := mul_nonneg hu.1
    (coordinateOffNoise_nonneg i hu (fun y => abs_nonneg _) x)
  have hbound := coordinateOffNoise_abs_bound i hu (qU i F) x
  have hb : -C ≤ B ∧ B ≤ C := by
    dsimp only [B, C]
    constructor
    · have h := mul_le_mul_of_nonneg_left hbound.1 hu.1
      nlinarith
    · exact mul_le_mul_of_nonneg_left hbound.2 hu.1
  have hfminus : qB            u F (setBit i false x) = A - B := by
    rw [zR]
    dsimp [A, B]
    ring
  have hfplus : qB            u F (setBit i true x) = A + B := by
    rw [zR]
    rfl
  have hsminus : qB            u (qQ             i F) (setBit i false x) = A - C := by
    rw [zR, coordinatePairMean_sortCoordinate, coordinatePairDifference_sortCoordinate]
    dsimp [A, C]
    ring
  have hsplus : qB            u (qQ             i F) (setBit i true x) = A + C := by
    rw [zR, coordinatePairMean_sortCoordinate, coordinatePairDifference_sortCoordinate]
    rfl
  have hsort := rearrangement_sign_bounds (sortCoordinate_signValued i hF)
  have hminus : A - C ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hsminus]
    exact noiseOperator_bounds hu.1 hu.2 hsort _
  have hplus : A + C ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hsplus]
    exact noiseOperator_bounds hu.1 hu.2 hsort _
  rw [hfminus, hfplus, hsminus, hsplus]
  simpa only [add_comm] using psi_symmetric_pair_mono A B C hc hb hminus hplus

theorem cubeAverage_psi_noise_sortCoordinate (i : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) {F : Cube n → ℝ} (hF : qJ F) :
    cubeAverage (fun x => psi (qB u F x)) ≤
      cubeAverage (fun x => psi (qB            u (qQ             i F) x)) := by
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Cube n))) =>
    psi_noise_sortCoordinate_pair i hu hF x)
  rw [sum_setBit_pair i (fun x => psi (qB u F x)),
    sum_setBit_pair i (fun x => psi (qB u (qQ i F) x))] at h
  have hs : (∑ x, psi (qB u F x)) ≤
      ∑ x, psi (qB            u (qQ             i F) x) := by linarith
  exact div_le_div_of_nonneg_right hs (qi n).le

theorem zr (F : Cube n → ℝ) :
    qA                 F = cubeAverage (fun x => psi (F x)) - psi (cubeAverage F) := by
  unfold qA qD entropy
  rw [qp, cubeAverage_const]
  ring

theorem informationDeficit_noise_sortCoordinate (i : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) {F : Cube n → ℝ} (hF : qJ F) :
    qA (qB u F) ≤
      qA                 (qB            u (qQ             i F)) := by
  rw [zr, zr,
    zB, zB, cubeAverage_sortCoordinate]
  exact sub_le_sub_right (cubeAverage_psi_noise_sortCoordinate i hu hF) _

def zk : List (Fin n) → (Cube n → ℝ) → Cube n → ℝ
  | [], F => F
  | i :: is, F => zk is (qQ i F)

theorem sortCoordinates_signValued (is : List (Fin n)) {F : Cube n → ℝ}
    (hF : qJ           F) : qJ           (zk              is F) := by
  induction is generalizing F with
  | nil => exact hF
  | cons i is ih => exact ih (sortCoordinate_signValued i hF)

theorem cubeAverage_sortCoordinates (is : List (Fin n)) (F : Cube n → ℝ) :
    cubeAverage (zk              is F) = cubeAverage F := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih => rw [zk, ih, cubeAverage_sortCoordinate]

theorem sortCoordinates_increasingIn (is : List (Fin n)) {F : Cube n → ℝ}
    (j : Fin n) (hj : j ∈ is ∨ zf j F) :
    zf             j (zk              is F) := by
  induction is generalizing F with
  | nil => exact hj.resolve_left (by simp)
  | cons i is ih =>
      apply ih
      rcases hj with hmem | hinc
      · rcases List.mem_cons.mp hmem with hji | hmem
        · subst j
          exact Or.inr (sortCoordinate_increasingIn i F)
        · exact Or.inl hmem
      · exact Or.inr (sortCoordinate_preserves_increasingIn i j hinc)

theorem informationDeficit_noise_sortCoordinates (is : List (Fin n)) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) {F : Cube n → ℝ} (hF : qJ F) :
    qA (qB u F) ≤
      qA                 (qB            u (zk              is F)) := by
  induction is generalizing F with
  | nil => exact le_rfl
  | cons i is ih =>
      exact (informationDeficit_noise_sortCoordinate i hu hF).trans
        (ih (sortCoordinate_signValued i hF))

theorem exists_increasing_informationDeficit_ge (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (F : Cube n → ℝ) (hF : qJ F) :
    ∃ G : Cube n → ℝ, qJ G ∧ qR G ∧
      cubeAverage G = cubeAverage F ∧
      qA                 (qB            u F) ≤ qA                 (qB            u G) := by
  classical
  let is : List (Fin n) := Finset.univ.toList
  refine ⟨zk is F, sortCoordinates_signValued is hF, ?_,
    cubeAverage_sortCoordinates is F, informationDeficit_noise_sortCoordinates is hu hF⟩
  apply zt
  intro j
  apply sortCoordinates_increasingIn is j
  exact Or.inl (by simp [is])

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.CurvatureCertificates
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

def bernsteinSum (d : ℕ) (B : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i, B i * (d.choose i.val : ℝ) * t ^ i.val * (1 - t) ^ (d - i.val)

theorem bernsteinSum_pos (d : ℕ) (B : Fin (d + 1) → ℝ)
    (hB : ∀ i, 0 < B i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < bernsteinSum d B t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  unfold bernsteinSum
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hB i).le (Nat.cast_nonneg _)) (pow_nonneg ht0 _))
      (pow_nonneg h1t _)
  · by_cases hlt : t < 1
    · refine ⟨⟨0, Nat.zero_lt_succ d⟩, Finset.mem_univ _, ?_⟩
      simpa only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, Nat.sub_zero] using
        mul_pos (hB ⟨0, Nat.zero_lt_succ d⟩) (pow_pos (sub_pos.mpr hlt) d)
    · have ht : t = 1 := le_antisymm ht1 (le_of_not_gt hlt)
      refine ⟨⟨d, Nat.lt_succ_self d⟩, Finset.mem_univ _, ?_⟩
      simpa [ht] using hB ⟨d, Nat.lt_succ_self d⟩

def curvatureT (z : ℝ) : ℝ :=
  1 + z / 3 + z ^ 2 / 5 + z ^ 3 / 7 + z ^ 4 / 9 + z ^ 5 / 11

def zn (z : ℝ) : ℝ :=
  347 / 500 - z / 2 - z ^ 2 / 12 - z ^ 3 / 30 - z ^ 4 / 56 - z ^ 5 / 90

def curvatureN (z : ℝ) : ℝ :=
  (1 - z) * (4 / 3 + (8 / 15) * z + (12 / 35) * z ^ 2 +
    (16 / 63) * z ^ 3 + (20 / 99) * z ^ 4) + (24 / 143) * z ^ 5

def curvaturePolynomial (z : ℝ) : ℝ :=
  2 * (1 - z) ^ 3 * curvatureT z ^ 3 - 3 * zn z ^ 2 * curvatureN z

private def qH : Fin 19 → ℝ :=
  ![(4591 / 62500 : ℝ),
    (49876 / 703125 : ℝ),
    (616620509 / 9036562500 : ℝ),
    (425343109 / 6506325000 : ℝ),
    (1239780551 / 19880437500 : ℝ),
    (8677345901149 / 146538704812500 : ℝ),
    (243668974553 / 4355288437500 : ℝ),
    (9012669336346771 / 171450284630625000 : ℝ),
    (1633213857973883 / 33281525840062500 : ℝ),
    (270017981574109469 / 5940752362451156250 : ℝ),
    (49027630438590434159 / 1176268967765328937500 : ℝ),
    (363078011510202773129 / 9624018827170873125000 : ℝ),
    (10171907529149910232987 / 303156593055882503437500 : ℝ),
    (4117638512237582389 / 141331745014397437500 : ℝ),
    (29341211329970780039 / 1199300807693601112500 : ℝ),
    (7749647417493214337891 / 395769266538888367125000 : ℝ),
    (14423931694547701552427 / 989423166347220917812500 : ℝ),
    (140069602865401114033 / 14550340681576778203125 : ℝ),
    (2753371080520712929 / 554298692631496312500 : ℝ)]

private theorem curvatureBernstein_pos (i : Fin 19) : 0 < qH                 i := by
  fin_cases i <;> norm_num [qH]

set_option maxRecDepth 4096 in
theorem curvaturePolynomial_bernstein (t : ℝ) :
    curvaturePolynomial ((2 / 3) * t) = bernsteinSum 18 qH                 t := by
  have e0 : qH ((0 : Fin 19)) = (4591 / 62500 : ℝ) := rfl
  have e1 : qH ((0 : Fin 18).succ) = (49876 / 703125 : ℝ) := rfl
  have e2 : qH ((0 : Fin 17).succ.succ) = (616620509 / 9036562500 : ℝ) := rfl
  have e3 : qH ((0 : Fin 16).succ.succ.succ) = (425343109 / 6506325000 : ℝ) := rfl
  have e4 : qH ((0 : Fin 15).succ.succ.succ.succ) = (1239780551 / 19880437500 : ℝ) := rfl
  have e5 : qH ((0 : Fin 14).succ.succ.succ.succ.succ) = (8677345901149 / 146538704812500 : ℝ) := rfl
  have e6 : qH ((0 : Fin 13).succ.succ.succ.succ.succ.succ) = (243668974553 / 4355288437500 : ℝ) := rfl
  have e7 : qH ((0 : Fin 12).succ.succ.succ.succ.succ.succ.succ) = (9012669336346771 / 171450284630625000 : ℝ) := rfl
  have e8 : qH ((0 : Fin 11).succ.succ.succ.succ.succ.succ.succ.succ) = (1633213857973883 / 33281525840062500 : ℝ) := rfl
  have e9 : qH ((0 : Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ) = (270017981574109469 / 5940752362451156250 : ℝ) := rfl
  have e10 : qH ((0 : Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (49027630438590434159 / 1176268967765328937500 : ℝ) := rfl
  have e11 : qH ((0 : Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (363078011510202773129 / 9624018827170873125000 : ℝ) := rfl
  have e12 : qH ((0 : Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (10171907529149910232987 / 303156593055882503437500 : ℝ) := rfl
  have e13 : qH ((0 : Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (4117638512237582389 / 141331745014397437500 : ℝ) := rfl
  have e14 : qH ((0 : Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (29341211329970780039 / 1199300807693601112500 : ℝ) := rfl
  have e15 : qH ((0 : Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (7749647417493214337891 / 395769266538888367125000 : ℝ) := rfl
  have e16 : qH ((0 : Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (14423931694547701552427 / 989423166347220917812500 : ℝ) := rfl
  have e17 : qH ((0 : Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (140069602865401114033 / 14550340681576778203125 : ℝ) := rfl
  have e18 : qH ((0 : Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) = (2753371080520712929 / 554298692631496312500 : ℝ) := rfl
  simp only [bernsteinSum, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  norm_num [qH, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]
  unfold curvaturePolynomial curvatureT zn curvatureN
  ring

theorem curvatureCertificate_pos {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2 / 3) :
    0 < curvaturePolynomial z := by
  have ht0 : 0 ≤ (3 / 2 : ℝ) * z := by positivity
  have ht1 : (3 / 2 : ℝ) * z ≤ 1 := by linarith
  have h := bernsteinSum_pos 18 qH curvatureBernstein_pos ht0 ht1
  rw [← curvaturePolynomial_bernstein] at h
  have he : (2 / 3 : ℝ) * ((3 / 2) * z) = z := by ring
  simpa only [he] using h

def lambdaPolynomial (b : ℝ) : ℝ :=
  4 - (5 / 2) * b - 5 * b ^ 2 - (7 / 4) * b ^ 3 + (56 / 15) * b ^ 4 +
    b ^ 5 + (15 / 14) * b ^ 6 + (3 / 8) * b ^ 7 + (8 / 15) * b ^ 8

private def lambdaBernsteinLow : Fin 9 → ℝ :=
  ![4,
    (241 / 64 : ℝ),
    (1537 / 448 : ℝ),
    (42755 / 14336 : ℝ),
    (217187 / 89600 : ℝ),
    (510487 / 286720 : ℝ),
    (8901163 / 8028160 : ℝ),
    (19161827 / 36700160 : ℝ),
    (1316227 / 4587520 : ℝ)]

private def zq : Fin 9 → ℝ :=
  ![(1316227 / 4587520 : ℝ),
    (7652479 / 36700160 : ℝ),
    (5432143 / 32112640 : ℝ),
    (2869523 / 16056320 : ℝ),
    (3747241 / 15052800 : ℝ),
    (1185781 / 3010560 : ℝ),
    (79071 / 125440 : ℝ),
    (5261 / 5376 : ℝ),
    (1229 / 840 : ℝ)]

private theorem lambdaBernsteinLow_pos (i : Fin 9) : 0 < lambdaBernsteinLow i := by
  fin_cases i <;> norm_num [lambdaBernsteinLow]

private theorem lambdaBernsteinHigh_pos (i : Fin 9) : 0 < zq                  i := by
  fin_cases i <;> norm_num [zq]

theorem lambdaPolynomial_bernstein_low (t : ℝ) :
    lambdaPolynomial ((3 / 4) * t) = bernsteinSum 8 lambdaBernsteinLow t := by
  unfold bernsteinSum
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [lambdaPolynomial, lambdaBernsteinLow, Fin.sum_univ_succ,
    Nat.descFactorial, Nat.factorial]
  ring

theorem lambdaPolynomial_bernstein_high (t : ℝ) :
    lambdaPolynomial (3 / 4 + (1 / 4) * t) = bernsteinSum 8 zq                  t := by
  unfold bernsteinSum
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [lambdaPolynomial, zq, Fin.sum_univ_succ,
    Nat.descFactorial, Nat.factorial]
  ring

theorem lambdaCertificate_pos {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < lambdaPolynomial b := by
  by_cases hb : b ≤ 3 / 4
  · have ht0 : 0 ≤ (4 / 3 : ℝ) * b := by positivity
    have ht1 : (4 / 3 : ℝ) * b ≤ 1 := by linarith
    have h := bernsteinSum_pos 8 lambdaBernsteinLow lambdaBernsteinLow_pos ht0 ht1
    rw [← lambdaPolynomial_bernstein_low] at h
    have he : (3 / 4 : ℝ) * ((4 / 3) * b) = b := by ring
    simpa only [he] using h
  · have ht0 : 0 ≤ 4 * b - 3 := by linarith
    have ht1 : 4 * b - 3 ≤ 1 := by linarith
    have h := bernsteinSum_pos 8 zq lambdaBernsteinHigh_pos ht0 ht1
    rw [← lambdaPolynomial_bernstein_high] at h
    have he : (3 / 4 : ℝ) + (1 / 4) * (4 * b - 3) = b := by ring
    simpa only [he] using h

theorem two_lt_exp_347_div_500 : (2 : ℝ) < Real.exp (347 / 500) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 347 / 500) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem ell_lt_347_div_500 : ell < 347 / 500 :=
  (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mpr two_lt_exp_347_div_500

theorem nineteen_lt_exp_three : (19 : ℝ) < Real.exp 3 := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_nineteen_lt_three : Real.log 19 < 3 :=
  (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 19)).mpr nineteen_lt_exp_three

theorem nine_halves_lt_exp_151_div_100 : (9 / 2 : ℝ) < Real.exp (151 / 100) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 151 / 100) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_nine_halves_lt_151_div_100 : Real.log (9 / 2) < 151 / 100 :=
  (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9 / 2)).mpr nine_halves_lt_exp_151_div_100

theorem ten_sevenths_lt_inv_ell : (10 / 7 : ℝ) < 1 / ell := by
  have hpos : 0 < ell := Real.log_pos (by norm_num)
  apply (lt_div_iff₀ hpos).mpr
  have h := ell_lt_347_div_500
  linarith

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.ComparisonEstimates
section

namespace OAI

noncomputable section

open Set

namespace LeanBlast.CourtadeKumar

def qd (u : ℝ) : ℝ :=
  100 / 81 + Real.log (9 / 10) - Real.log u

def comparisonBracket (u : ℝ) : ℝ :=
  (1 + u ^ 2 / 3) * qd u - 1 / 3

theorem comparisonC_eq_log_div {u : ℝ} (hu : 0 < u) :
    qd          u = 100 / 81 + Real.log ((9 / 10) / u) := by
  rw [Real.log_div (by norm_num : (9 / 10 : ℝ) ≠ 0) hu.ne']
  unfold qd
  ring

theorem comparisonC_lt_eleven_fourths {u : ℝ} (hu : (1 / 5 : ℝ) ≤ u) :
    qd          u < 11 / 4 := by
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 5) hu
  have hbase : Real.log (9 / 10 : ℝ) - Real.log (1 / 5 : ℝ) =
      Real.log (9 / 2 : ℝ) := by
    rw [← Real.log_div (by norm_num : (9 / 10 : ℝ) ≠ 0)
      (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    norm_num
  have hnum := log_nine_halves_lt_151_div_100
  unfold qd
  linarith

theorem hasDerivAt_comparisonC {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt qd          (-u⁻¹) u := by
  exact (Real.hasDerivAt_log hu).const_sub (100 / 81 + Real.log (9 / 10 : ℝ))

theorem zm {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt comparisonBracket
      (u * (2 * qd          u - 1) / 3 - 1 / u) u := by
  have hp : HasDerivAt (fun v : ℝ => 1 + v ^ 2 / 3) (2 * u / 3) u := by
    convert! (((hasDerivAt_id u).pow 2).div_const 3).const_add 1 using 1
    simp
  convert! (hp.mul (hasDerivAt_comparisonC hu)).sub_const (1 / 3) using 1
  field_simp
  ring

theorem comparisonBracket_derivative_neg {u : ℝ}
    (hu0 : (1 / 5 : ℝ) ≤ u) (hu1 : u ≤ (5 / 8 : ℝ)) :
    u * (2 * qd          u - 1) / 3 - 1 / u < 0 := by
  have hu : 0 < u := by linarith
  have hC := comparisonC_lt_eleven_fourths hu0
  have hu2 : u ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (5 / 8 : ℝ) - u by linarith)
      (show 0 ≤ (5 / 8 : ℝ) + u by linarith)]
  have hmul : u ^ 2 * (2 * qd          u - 1) ≤ (9 / 2 : ℝ) * u ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 2 * qd          u - 1 ≤ (9 / 2 : ℝ) by
      linarith) (sq_nonneg u)
    nlinarith
  apply (mul_lt_mul_iff_left₀ hu).mp
  have heq : (u * (2 * qd u - 1) / 3 - 1 / u) * u =
      u ^ 2 * (2 * qd          u - 1) / 3 - 1 := by
    field_simp
  rw [heq, zero_mul]
  nlinarith

theorem comparisonBracket_antitone :
    AntitoneOn comparisonBracket (Icc (1 / 5 : ℝ) (5 / 8)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro u hu
    exact (zm                           (by linarith [hu.1])).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : u ∈ Icc (1 / 5 : ℝ) (5 / 8) := interior_subset hu
    exact (zm                           (by linarith [hu'.1])).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Icc (1 / 5 : ℝ) (5 / 8) := interior_subset hu
    rw [(zm                           (by linarith [hu'.1])).deriv]
    exact (comparisonBracket_derivative_neg hu'.1 hu'.2).le

theorem comparisonC_middle_bound {u : ℝ}
    (hu0 : (1 / 5 : ℝ) ≤ u) (hu1 : u ≤ (5 / 8 : ℝ)) :
    (1 + u ^ 2 / 3) * qd          u - 1 / 3 ≤ (5 / 2 : ℝ) := by
  have hanti := comparisonBracket_antitone
    (show (1 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) (5 / 8) by constructor <;> norm_num)
    (show u ∈ Icc (1 / 5 : ℝ) (5 / 8) from ⟨hu0, hu1⟩) hu0
  have hbase : comparisonBracket (1 / 5 : ℝ) < (5 / 2 : ℝ) := by
    have hC := comparisonC_lt_eleven_fourths (show (1 / 5 : ℝ) ≤ 1 / 5 by norm_num)
    unfold comparisonBracket
    norm_num
    linarith
  exact hanti.trans hbase.le

theorem comparisonC_integral_bracket_nonneg {u : ℝ}
    (hu : 0 < u) (hu9 : u ≤ (9 / 10 : ℝ)) :
    0 ≤ 1 - u ^ 2 * qd          u := by
  have hlog := Real.log_le_sub_one_of_pos
    (div_pos (by norm_num : (0 : ℝ) < 9 / 10) hu)
  have hC : qd          u ≤ 100 / 81 + (9 / 10) / u - 1 := by
    rw [comparisonC_eq_log_div hu]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hC (sq_nonneg u)
  have heq : u ^ 2 * (100 / 81 + (9 / 10) / u - 1) =
      (19 / 81 : ℝ) * u ^ 2 + (9 / 10 : ℝ) * u := by
    field_simp
    ring
  rw [heq] at hmul
  have hu2 : u ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (9 / 10 : ℝ) - u by linarith)
      (show 0 ≤ (9 / 10 : ℝ) + u by linarith)]
  nlinarith

theorem comparison_large_regime (m u B P S v : ℝ)
    (hB0 : 0 ≤ B) (hB : B ≤ m ^ 2 * (ell - 1 / 2))
    (hP : u ^ 2 / 2 ≤ P)
    (hS : S ≤ (1 - m ^ 2) * P + B * (1 - v))
    (hu : (5 / 8 : ℝ) ≤ u) (hv : 0 ≤ v) : S ≤ P := by
  have hlevel : ell - 1 / 2 ≤ P := by
    have hell := ell_lt_347_div_500
    nlinarith [sq_nonneg (u - 5 / 8)]
  have hcorrection : B * (1 - v) ≤ m ^ 2 * P := by
    calc
      B * (1 - v) ≤ B := by nlinarith [mul_nonneg hB0 hv]
      _ ≤ m ^ 2 * (ell - 1 / 2) := hB
      _ ≤ m ^ 2 * P := mul_le_mul_of_nonneg_left hlevel (sq_nonneg m)
  nlinarith

theorem comparison_middle_regime (m u B P S v : ℝ)
    (hB0 : 0 ≤ B) (hB : B ≤ m ^ 2 * (ell - 1 / 2))
    (hP : u ^ 2 / 2 ≤ P)
    (hS : S ≤ (1 - m ^ 2) * P + B * (1 - v))
    (hv : 1 - v ≤ (5 / 2 : ℝ) * u ^ 2) : S ≤ P := by
  have hell : (ell - 1 / 2) * (5 / 2 : ℝ) ≤ 1 / 2 := by
    have h := ell_lt_347_div_500
    linarith
  have hcorrection : B * (1 - v) ≤ m ^ 2 * P := by
    calc
      B * (1 - v) ≤ B * ((5 / 2 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hv hB0
      _ ≤ (m ^ 2 * (ell - 1 / 2)) * ((5 / 2 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ m ^ 2 * (u ^ 2 / 2) := by
        have h := mul_le_mul_of_nonneg_left hell
          (mul_nonneg (sq_nonneg m) (sq_nonneg u))
        nlinarith
      _ ≤ m ^ 2 * P := mul_le_mul_of_nonneg_left hP (sq_nonneg m)
  nlinarith

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.InverseScalars
section

namespace OAI

noncomputable section

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

def psiInv (s : ℝ) : ℝ := Function.invFunOn psi (Set.Icc 0 1) s

def r (s : ℝ) : ℝ := psiInv s * Real.artanh (psiInv s)

def rDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 2 else
    1 + psiInv s / ((1 - (psiInv s) ^ 2) * Real.artanh (psiInv s))

def qk (s : ℝ) : ℝ :=
  if s ≤ 0 then 4 / 3 else
    (((1 + (psiInv s) ^ 2) * Real.artanh (psiInv s) - psiInv s) /
      ((1 - (psiInv s) ^ 2) ^ 2 * (Real.artanh (psiInv s)) ^ 3))

def rGap (s : ℝ) : ℝ := r s - 2 * s

def L (x : ℝ) : ℝ :=
  if 0 < x ∧ x < ell then rGap (ell - x) else 0

def LDeriv (x : ℝ) : ℝ :=
  if 0 < x ∧ x < ell then 2 - rDeriv (ell - x) else 0

def s0 : ℝ := psi (1 / 5)

def K (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else
    if s ≤ s0 then rGap s else rGap s0 + (rDeriv s0 - 2) * (s - s0)

def KDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else
    if s ≤ s0 then rDeriv s - 2 else rDeriv s0 - 2

theorem psiInv_mem_of_mem_image {s : ℝ} (hs : s ∈ psi '' Set.Icc 0 1) :
    psiInv s ∈ Set.Icc 0 1 :=
  Function.invFunOn_mem hs

theorem psi_psiInv_of_mem_image {s : ℝ} (hs : s ∈ psi '' Set.Icc 0 1) :
    psi (psiInv s) = s :=
  Function.invFunOn_eq hs

@[simp] theorem rDeriv_zero : rDeriv 0 = 2 := by simp [rDeriv]
@[simp] theorem rSecondDeriv_zero : qk           0 = 4 / 3 := by simp [qk]
@[simp] theorem K_zero : K 0 = 0 := by simp [K]
@[simp] theorem KDeriv_zero : KDeriv 0 = 0 := by simp [KDeriv]

theorem zs                  {x : ℝ} (hx : ell ≤ x) : L x = 0 := by
  simp [L, not_lt.mpr hx]

theorem L_eq_rGap {x : ℝ} (hx : x ∈ Set.Ioo 0 ell) :
    L x = rGap (ell - x) := by simp [L, hx.1, hx.2]

theorem K_eq_rGap {s : ℝ} (hs : 0 < s) (hs0 : s ≤ s0) : K s = rGap s := by
  simp [K, not_le.mpr hs, hs0]

theorem K_eq_tangent {s : ℝ} (hs : 0 < s) (hs0 : s0 ≤ s) :
    K s = rGap s0 + (rDeriv s0 - 2) * (s - s0) := by
  rcases hs0.eq_or_lt with rfl | hs0
  · simp [K, not_le.mpr hs]
  · simp [K, not_le.mpr hs, not_le.mpr hs0]

theorem image_psi_Icc : psi '' Icc 0 1 = Icc 0 ell := by
  simpa only [psi_zero, psi_one] using
    continuous_psi.continuousOn.image_Icc_of_monotoneOn
      (by norm_num : (0 : ℝ) ≤ 1) strictMonoOn_psi.monotoneOn

theorem psiInv_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 ell) : psiInv s ∈ Icc 0 1 := by
  exact psiInv_mem_of_mem_image (image_psi_Icc.symm ▸ hs)

theorem psi_psiInv_Icc {s : ℝ} (hs : s ∈ Icc 0 ell) : psi (psiInv s) = s := by
  exact psi_psiInv_of_mem_image (image_psi_Icc.symm ▸ hs)

theorem psiInv_psi {u : ℝ} (hu : u ∈ Icc 0 1) : psiInv (psi u) = u :=
  strictMonoOn_psi.injOn.leftInvOn_invFunOn hu

@[simp] theorem psiInv_zero : psiInv 0 = 0 := by
  simpa only [psi_zero] using psiInv_psi (show (0 : ℝ) ∈ Icc 0 1 by norm_num)

@[simp] theorem psiInv_ell : psiInv ell = 1 := by
  simpa only [psi_one] using psiInv_psi (show (1 : ℝ) ∈ Icc 0 1 by norm_num)

@[simp] theorem r_zero : r 0 = 0 := by simp [r]
@[simp] theorem rGap_zero : rGap 0 = 0 := by simp [rGap]

theorem psi_psiInv {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) : psi (psiInv s) = s :=
  psi_psiInv_Icc ⟨hs, hsell.le⟩

theorem psiInv_mem_Ico {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) :
    psiInv s ∈ Ico 0 1 := by
  have hu := psiInv_mem_Icc ⟨hs, hsell.le⟩
  refine ⟨hu.1, ?_⟩
  by_contra h
  have he : psiInv s = 1 := le_antisymm hu.2 (le_of_not_gt h)
  have hv := psi_psiInv hs hsell
  rw [he, psi_one] at hv
  linarith

theorem zc             {s : ℝ} (hs : s ∈ Ioo 0 ell) : psiInv s ∈ Ioo 0 1 := by
  have hu := psiInv_mem_Ico hs.1.le hs.2
  refine ⟨?_, hu.2⟩
  by_contra h
  have he : psiInv s = 0 := le_antisymm (le_of_not_gt h) hu.1
  have hv := psi_psiInv hs.1.le hs.2
  rw [he, psi_zero] at hv
  linarith [hs.1]

def psiOrderIso : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) ell where
  toFun u := ⟨psi u, image_psi_Icc ▸ mem_image_of_mem psi u.property⟩
  invFun s := ⟨psiInv s, psiInv_mem_Icc s.property⟩
  left_inv u := Subtype.ext (psiInv_psi u.property)
  right_inv s := Subtype.ext (psi_psiInv_Icc s.property)
  map_rel_iff' := by
    intro u v
    exact strictMonoOn_psi.le_iff_le u.property v.property

theorem continuousOn_psiInv : ContinuousOn psiInv (Icc 0 ell) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp psiOrderIso.symm.continuous

theorem continuousAt_psiInv {s : ℝ} (hs : s ∈ Ioo 0 ell) : ContinuousAt psiInv s :=
  (continuousOn_psiInv s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)

theorem r_psi_nonneg {u : ℝ} (hu : u ∈ Icc 0 1) :
    r (psi u) = u * Real.artanh u := by rw [r, psiInv_psi hu]

theorem r_psi {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    r (psi u) = u * Real.artanh u := by
  by_cases h0 : 0 ≤ u
  · exact r_psi_nonneg ⟨h0, hu.2.le⟩
  · have hn : -u ∈ Ioo (-1) 1 := by constructor <;> linarith [hu.1, hu.2]
    have hodd : Real.artanh (-u) = -Real.artanh u := by
      rw [zV hn, zV hu]
      simp only [sub_eq_add_neg, neg_neg]
      ring
    calc
      r (psi u) = r (psi (-u)) := by rw [psi_neg]
      _ = (-u) * Real.artanh (-u) := r_psi_nonneg ⟨by linarith, hn.2.le⟩
      _ = u * Real.artanh u := by rw [hodd]; ring

theorem s0_pos : 0 < s0 := by
  change 0 < psi (1 / 5)
  rw [← psi_zero]
  exact strictMonoOn_psi (by norm_num) (by norm_num) (by norm_num)

theorem s0_lt_ell : s0 < ell := psi_lt_ell (by norm_num)

theorem hasDerivAt_psiInv {s : ℝ} (hs : s ∈ Ioo 0 ell) :
    HasDerivAt psiInv (Real.artanh (psiInv s))⁻¹ s := by
  have hu := zc hs
  apply HasDerivAt.of_local_left_inverse (continuousAt_psiInv hs)
    (hasDerivAt_psi ⟨by linarith [hu.1], hu.2⟩) (Real.artanh_pos hu).ne'
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact psi_psiInv ht.1.le ht.2

theorem continuousOn_r : ContinuousOn r (Ico 0 ell) := by
  have hi : ContinuousOn psiInv (Ico 0 ell) :=
    continuousOn_psiInv.mono (fun _ h => ⟨h.1, h.2.le⟩)
  intro s hs
  have hu := psiInv_mem_Ico hs.1 hs.2
  exact (hi s hs).mul
    ((qh                ⟨by linarith [hu.1], hu.2⟩).continuousAt.comp_continuousWithinAt
      (hi s hs))

theorem hasDerivAt_r {s : ℝ} (hs : s ∈ Ioo 0 ell) : HasDerivAt r (rDeriv s) s := by
  have hu := zc hs
  have hi := hasDerivAt_psiInv hs
  have ht := (qh                ⟨by linarith [hu.1], hu.2⟩).comp s hi
  have hn : Real.artanh (psiInv s) ≠ 0 := (Real.artanh_pos hu).ne'
  have hq : 1 - (psiInv s) ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  convert! hi.mul ht using 1
  unfold rDeriv
  rw [if_neg (not_le.mpr hs.1)]
  simp only [Function.comp_apply]
  field_simp

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.EndpointLimits
section

namespace OAI

noncomputable section

open Filter Set
open scoped Topology

namespace LeanBlast.CourtadeKumar

theorem tendsto_artanh_div_id_zero_right :
    Tendsto (fun u : ℝ => Real.artanh u / u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.artanh 1 0 := by
    simpa using qh                (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right

theorem tendsto_id_div_artanh_zero_right :
    Tendsto (fun u : ℝ => u / Real.artanh u) (𝓝[>] 0) (𝓝 1) := by
  simpa only [inv_div, inv_one] using
    tendsto_artanh_div_id_zero_right.inv₀ (show (1 : ℝ) ≠ 0 by norm_num)

theorem zO :
    Tendsto (fun u : ℝ => 1 + u / ((1 - u ^ 2) * Real.artanh u))
      (𝓝[>] 0) (𝓝 2) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hden : Tendsto (fun u : ℝ => 1 - u ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hu.pow 2)
  have hquot := tendsto_id_div_artanh_zero_right.div hden (show (1 : ℝ) ≠ 0 by norm_num)
  have hadd :
    Tendsto (fun u : ℝ => 1 + (u / Real.artanh u) / (1 - u ^ 2))
      (𝓝[>] 0) (𝓝 ((1 : ℝ) + 1 / 1)) := tendsto_const_nhds.add hquot
  norm_num [div_div, mul_comm] at hadd ⊢
  exact hadd

theorem tendsto_artanh_mul_id_div_psi_zero_right :
    Tendsto (fun u : ℝ => (u * Real.artanh u) / psi u) (𝓝[>] 0) (𝓝 2) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hda : HasDerivAt Real.artanh 1 0 := by
    simpa using qh                (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
  have ha : Tendsto Real.artanh (𝓝[>] 0) (𝓝 0) := by
    simpa using hda.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto psi (𝓝[>] 0) (𝓝 0) := by
    simpa [psi] using
      (hasDerivAt_psi (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hquot : Tendsto
      (fun u : ℝ => (Real.artanh u + u / (1 - u ^ 2)) / Real.artanh u)
      (𝓝[>] 0) (𝓝 2) := by
    apply zO.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hne : Real.artanh u ≠ 0 := ne_of_gt (Real.artanh_pos hu)
    rw [add_div, div_self hne, div_div]
  apply HasDerivAt.lhopital_zero_right_on_Ioo
    (f' := fun u => Real.artanh u + u / (1 - u ^ 2))
    (g' := Real.artanh) (show (0 : ℝ) < 1 by norm_num)
  · intro u hu
    convert! (hasDerivAt_id u).mul
      (qh                (show u ∈ Ioo (-1) 1 from ⟨by linarith [hu.1], hu.2⟩)) using 1
    simp [id_eq, div_eq_mul_inv]
  · intro u hu
    exact hasDerivAt_psi ⟨by linarith [hu.1], hu.2⟩
  · intro u hu
    exact ne_of_gt (Real.artanh_pos hu)
  · simpa using hu.mul ha
  · exact hp
  · exact hquot

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.EntropySeries
section

namespace OAI

noncomputable section

open Set Filter Finset
open scoped Topology BigOperators

namespace LeanBlast.CourtadeKumar

def ql (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))

theorem psiCoeff_pos (k : ℕ) : 0 < ql       k := by unfold ql; positivity

theorem zL (k : ℕ) : 0 ≤ ql k := (psiCoeff_pos k).le

@[simp] theorem psiCoeff_zero : ql       0 = 1 / 2 := by norm_num [ql]

theorem hasSum_artanh {v : ℝ} (hv : |v| < 1) :
    HasSum (fun k : ℕ => v ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (Real.artanh v) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one hv).mul_left (1 / 2)
  convert! h using 1
  · ext k
    ring
  · rw [zV (abs_lt.mp hv)]
    ring

theorem hasSum_mul_artanh {v : ℝ} (hv : |v| < 1) :
    HasSum (fun k : ℕ => (2 * ((k : ℝ) + 1)) * ql k * v ^ (2 * (k + 1)))
      (v * Real.artanh v) := by
  have h := (hasSum_artanh hv).mul_left v
  convert! h using 1
  ext k
  have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
  unfold ql
  field_simp

theorem psi_eq_mul_artanh_add_log {v : ℝ} (hv : |v| < 1) :
    psi v = v * Real.artanh v + 1 / 2 * Real.log (1 - v ^ 2) := by
  have hp : 1 + v ≠ 0 := by linarith [(abs_lt.mp hv).1]
  have hm : 1 - v ≠ 0 := by linarith [(abs_lt.mp hv).2]
  have hl : Real.log (1 - v ^ 2) = Real.log (1 + v) + Real.log (1 - v) := by
    rw [← Real.log_mul hp hm]
    congr 1
    ring
  rw [zV (abs_lt.mp hv), hl]
  unfold psi
  ring

theorem hasSum_psi {v : ℝ} (hv : |v| < 1) :
    HasSum (fun k : ℕ => ql       k * v ^ (2 * (k + 1))) (psi v) := by
  have hv2 : |v ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg v)]
    have h1 : 0 < 1 + v := by linarith [(abs_lt.mp hv).1]
    have h2 : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
    nlinarith [mul_pos h1 h2]
  have h := ((hasSum_artanh hv).mul_left v).add
    ((Real.hasSum_pow_div_log_of_abs_lt_one hv2).mul_left (-(1 / 2)))
  convert! h using 1
  · ext k
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    unfold ql
    field_simp
    ring
  · rw [psi_eq_mul_artanh_add_log hv]
    ring

theorem zp {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, v ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤ Real.artanh v := by
  have h := hasSum_artanh (show |v| < 1 by rwa [abs_of_nonneg hv0])
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range m) (fun k hk => by positivity)

theorem sum_range_psi_le {v : ℝ} (hv : |v| < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, ql       k * v ^ (2 * (k + 1))) ≤ psi v := by
  have h := hasSum_psi hv
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range m) (fun k hk =>
    mul_nonneg (zL k) (Even.pow_nonneg (even_two_mul (k + 1)) v))

theorem summable_psiCoeff : Summable ql       := by
  have h : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  apply Summable.of_nonneg_of_le zL ?_ h
  intro k
  unfold ql
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.ArtanhBounds
section

namespace OAI

namespace LeanBlast.CourtadeKumar

theorem self_le_artanh {u : ℝ} (hu : u ∈ Set.Ico 0 1) : u ≤ Real.artanh u := by
  simpa using zp hu.1 hu.2 1

theorem artanh_le_div_one_sub_sq {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    Real.artanh u ≤ u / (1 - u ^ 2) := by
  have huabs : |u| < 1 := by simpa only [abs_of_nonneg hu.1] using hu.2
  have hu2 : u ^ 2 < 1 := by
    have hmul := mul_pos (sub_pos.mpr hu.2) (show 0 < 1 + u by linarith [hu.1])
    nlinarith
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left u
  have hseries := hasSum_artanh huabs
  have hle : Real.artanh u ≤ u * (1 - u ^ 2)⁻¹ := by
    apply hasSum_le _ hseries hgeom
    intro k
    have hpow : u ^ (2 * k + 1) = u * (u ^ 2) ^ k := by
      rw [pow_add, pow_one, pow_mul]
      ring
    rw [hpow]
    exact div_le_self (mul_nonneg hu.1 (pow_nonneg (sq_nonneg u) k))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simpa only [div_eq_mul_inv] using hle

theorem one_sub_sq_mul_artanh_le_self {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    (1 - u ^ 2) * Real.artanh u ≤ u := by
  have hden : 0 < 1 - u ^ 2 := by
    have hmul := mul_pos (sub_pos.mpr hu.2) (show 0 < 1 + u by linarith [hu.1])
    nlinarith
  have hle := (le_div_iff₀ hden).mp (artanh_le_div_one_sub_sq hu)
  simpa only [mul_comm] using hle

end LeanBlast.CourtadeKumar

end OAI

end

-- OAI.InformationTheory.BooleanNoise.InverseRegularity
section

namespace OAI

noncomputable section

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

theorem psi_pos_of_pos {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : 0 < psi u := by
  simpa only [psi_zero] using
    strictMonoOn_psi (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hu.le, hu1⟩ hu

theorem rDeriv_psi {u : ℝ} (hu : u ∈ Ioo 0 1) :
    rDeriv (psi u) = 1 + u / ((1 - u ^ 2) * Real.artanh u) := by
  simp only [rDeriv, if_neg (not_le.mpr (psi_pos_of_pos hu.1 hu.2.le)),
    psiInv_psi ⟨hu.1.le, hu.2.le⟩]

theorem hasDerivAt_rDerivativeFormula {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun v => 1 + v / ((1 - v ^ 2) * Real.artanh v))
      (((1 + u ^ 2) * Real.artanh u - u) /
        ((1 - u ^ 2) ^ 2 * (Real.artanh u) ^ 2)) u := by
  have ht : Real.artanh u ≠ 0 := (Real.artanh_pos hu).ne'
  have hq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have hd := (((hasDerivAt_id u).pow 2).const_sub 1).mul
    (qh                ⟨by linarith [hu.1], hu.2⟩)
  have h := ((hasDerivAt_id u).div hd (mul_ne_zero hq ht)).const_add 1
  convert! h using 1
  dsimp
  field_simp [hq, ht]
  ring

theorem zE {s : ℝ} (hs : s ∈ Ioo 0 ell) :
    HasDerivAt rDeriv (qk           s) s := by
  have hu := zc hs
  have h := (hasDerivAt_rDerivativeFormula hu).comp s (hasDerivAt_psiInv hs)
  have he : rDeriv =ᶠ[𝓝 s]
      (fun z => 1 + psiInv z / ((1 - (psiInv z) ^ 2) * Real.artanh (psiInv z))) := by
    filter_upwards [Ioi_mem_nhds hs.1] with z hz
    simp only [rDeriv, if_neg (not_le.mpr (show 0 < z from hz))]
  apply (h.congr_of_eventuallyEq he).congr_deriv
  have ht : Real.artanh (psiInv s) ≠ 0 := (Real.artanh_pos hu).ne'
  have hq : 1 - (psiInv s) ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  simp only [qk, if_neg (not_le.mpr hs.1)]
  field_simp [hq, ht]

theorem continuousOn_rGap : ContinuousOn rGap (Ico 0 ell) :=
  continuousOn_r.sub (continuous_const.mul continuous_id).continuousOn

theorem hasDerivAt_rGap {s : ℝ} (hs : s ∈ Ioo 0 ell) :
    HasDerivAt rGap (rDeriv s - 2) s := by
  convert! (hasDerivAt_r hs).sub ((hasDerivAt_id s).const_mul 2) using 1
  simp

theorem L_ell_sub {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) :
    L (ell - s) = r s - 2 * s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [L]
  · have hx : 0 < ell - s ∧ ell - s < ell := by constructor <;> linarith
    simp only [L, if_pos hx, rGap, sub_sub_cancel]

theorem L_entropy {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    L (entropy u) = r (psi u) - 2 * psi u :=
  L_ell_sub (psi_nonneg u) (psi_lt_ell hu)

theorem LDeriv_entropy {u : ℝ} (hu : u ∈ Ioo 0 1) :
    LDeriv (entropy u) = 2 - rDeriv (psi u) := by
  have hp := psi_pos_of_pos hu.1 hu.2.le
  have hpl := psi_lt_ell (show u ∈ Ioo (-1) 1 by constructor <;> linarith [hu.1, hu.2])
  have hx : 0 < entropy u ∧ entropy u < ell := by unfold entropy; constructor <;> linarith
  rw [LDeriv, if_pos hx]
  simp only [entropy, sub_sub_cancel]

theorem hasDerivAt_L_of_lt {x : ℝ} (hx : x ∈ Ioo 0 ell) :
    HasDerivAt L (LDeriv x) x := by
  have hs : ell - x ∈ Ioo 0 ell := by constructor <;> linarith [hx.1, hx.2]
  have h := (hasDerivAt_rGap hs).comp x ((hasDerivAt_id x).const_sub ell)
  have he : L =ᶠ[𝓝 x] (fun z => rGap (ell - z)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact L_eq_rGap hz
  apply (h.congr_of_eventuallyEq he).congr_deriv
  rw [LDeriv, if_pos (show 0 < x ∧ x < ell from hx)]
  ring

theorem hasDerivAt_LDeriv_of_lt {x : ℝ} (hx : x ∈ Ioo 0 ell) :
    HasDerivAt LDeriv (qk           (ell - x)) x := by
  have hs : ell - x ∈ Ioo 0 ell := by constructor <;> linarith [hx.1, hx.2]
  have h := ((zE hs).comp x ((hasDerivAt_id x).const_sub ell)).const_sub 2
  have he : LDeriv =ᶠ[𝓝 x] (fun z => 2 - rDeriv (ell - z)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact if_pos hz
  apply (h.congr_of_eventuallyEq he).congr_deriv
  ring

theorem rDeriv_ge_two {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) : 2 ≤ rDeriv s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · have hu := zc ⟨hs, hsell⟩
    have hq : 0 < 1 - (psiInv s) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < 1 + psiInv s by linarith [hu.1])]
    have ht := Real.artanh_pos hu
    have hb := one_sub_sq_mul_artanh_le_self ⟨hu.1.le, hu.2⟩
    have hd : 1 ≤ psiInv s / ((1 - (psiInv s) ^ 2) * Real.artanh (psiInv s)) :=
      (le_div_iff₀ (mul_pos hq ht)).mpr (by simpa using hb)
    simp only [rDeriv, if_neg (not_le.mpr hs)]
    linarith

theorem rSecondDeriv_pos {s : ℝ} (hs : s ∈ Ioo 0 ell) : 0 < qk           s := by
  have hu := zc hs
  have hq : 0 < 1 - (psiInv s) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < 1 + psiInv s by linarith [hu.1])]
  have ht := Real.artanh_pos hu
  have hb := self_le_artanh ⟨hu.1.le, hu.2⟩
  have hn : 0 < (1 + (psiInv s) ^ 2) * Real.artanh (psiInv s) - psiInv s := by
    nlinarith [mul_pos (sq_pos_of_pos hu.1) ht]
  simp only [qk, if_neg (not_le.mpr hs.1)]
  exact div_pos hn (mul_pos (sq_pos_of_pos hq) (pow_pos ht 3))

theorem convexOn_r : ConvexOn ℝ (Ico 0 ell) r := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := rDeriv) (f'' := qk) (convex_Ico 0 ell) continuousOn_r ?_ ?_ ?_
  · intro s hs
    exact (hasDerivAt_r (by simpa using hs)).hasDerivWithinAt
  · intro s hs
    exact (zE                (by simpa using hs)).hasDerivWithinAt
  · intro s hs
    exact (rSecondDeriv_pos (by simpa using hs)).le

theorem convexOn_rGap : ConvexOn ℝ (Ico 0 ell) rGap := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun s => rDeriv s - 2) (f'' := qk)
    (convex_Ico 0 ell) continuousOn_rGap ?_ ?_ ?_
  · intro s hs
    exact (hasDerivAt_rGap (by simpa using hs)).hasDerivWithinAt
  · intro s hs
    simpa only [sub_zero] using
      ((zE                (by simpa using hs)).sub_const 2).hasDerivWithinAt
  · intro s hs
    exact (rSecondDeriv_pos (by simpa using hs)).le

theorem monotoneOn_rGap : MonotoneOn rGap (Ico 0 ell) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => rDeriv s - 2)
    (convex_Ico 0 ell) continuousOn_rGap ?_ ?_
  · intro s hs
    exact (hasDerivAt_rGap (by simpa using hs)).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Ioo 0 ell := by simpa using hs
    exact sub_nonneg.mpr (rDeriv_ge_two hs'.1.le hs'.2)

theorem rGap_nonneg {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) : 0 ≤ rGap s := by
  simpa only [rGap_zero] using monotoneOn_rGap ⟨le_rfl, ell_pos⟩ ⟨hs, hsell⟩ hs

theorem monotoneOn_rDeriv : MonotoneOn rDeriv (Ico 0 ell) := by
  have hm : MonotoneOn rDeriv (Ioo 0 ell) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := qk)
      (convex_Ioo 0 ell) ?_ ?_ ?_
    · exact fun s hs => (zE hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (zE                (by simpa using hs)).hasDerivWithinAt
    · intro s hs
      exact (rSecondDeriv_pos (by simpa using hs)).le
  intro s hs t ht hst
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa only [rDeriv_zero] using rDeriv_ge_two ht.1 ht.2
  · exact hm ⟨hs0, hs.2⟩ ⟨lt_of_lt_of_le hs0 hst, ht.2⟩ hst

theorem tendsto_psiInv_zero_right : Tendsto psiInv (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Tendsto psiInv (𝓝[≥] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE ell_pos, psiInv_zero] using
      continuousOn_psiInv 0 ⟨le_rfl, ell_pos.le⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ell_pos] with s hs
  exact (zc hs).1

theorem tendsto_rDeriv_zero_right : Tendsto rDeriv (𝓝[>] 0) (𝓝 2) := by
  apply (zO.comp tendsto_psiInv_zero_right).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, rDeriv, if_neg (not_le.mpr (show 0 < s from hs))]

theorem continuousOn_rDeriv : ContinuousOn rDeriv (Ico 0 ell) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs0
  · have hright : ContinuousWithinAt rDeriv (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, rDeriv_zero] using tendsto_rDeriv_zero_right
    apply hright.insert.mono
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · exact (zE ⟨hs0, hs.2⟩).continuousAt.continuousWithinAt

theorem tendsto_r_div_zero_right :
    Tendsto (fun s : ℝ => r s / s) (𝓝[>] 0) (𝓝 2) := by
  apply (tendsto_artanh_mul_id_div_psi_zero_right.comp tendsto_psiInv_zero_right).congr'
  filter_upwards [Ioo_mem_nhdsGT ell_pos] with s hs
  simp only [Function.comp_apply, r, psi_psiInv hs.1.le hs.2]

theorem hasDerivWithinAt_r_zero : HasDerivWithinAt r 2 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have he : slope r 0 = fun s : ℝ => r s / s := by
    ext s
    simp only [slope_def_field, r_zero, sub_zero]
  rw [he]
  exact tendsto_r_div_zero_right

theorem hasDerivWithinAt_rGap_zero : HasDerivWithinAt rGap 0 (Ici 0) 0 := by
  convert! hasDerivWithinAt_r_zero.sub
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt) using 1
  simp

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.SmallCurvatureAux
section

namespace OAI

namespace LeanBlast.CourtadeKumar

theorem artanh_le_cubic_tail {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    Real.artanh u ≤ u + u ^ 3 / (3 * (1 - u ^ 2)) := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u < 1 := hu.2
  have huabs : |u| < 1 := by rwa [abs_of_nonneg hu0]
  have hu2 : u ^ 2 < 1 := by nlinarith [sq_nonneg (u - 1)]
  have hseries := hasSum_artanh huabs
  have htail : HasSum
      (fun k : ℕ => u ^ (2 * (k + 1) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 1))
      (Real.artanh u - u) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hseries
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left (u ^ 3 / 3)
  have hle : Real.artanh u - u ≤ (u ^ 3 / 3) * (1 - u ^ 2)⁻¹ := by
    apply hasSum_le _ htail hgeom
    intro k
    have hpow : u ^ (2 * (k + 1) + 1) = u ^ 3 * (u ^ 2) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, pow_mul]
    rw [hpow]
    calc
      _ ≤ (u ^ 3 * (u ^ 2) ^ k) / 3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = _ := by ring
  calc
    Real.artanh u = u + (Real.artanh u - u) := by ring
    _ ≤ u + (u ^ 3 / 3) * (1 - u ^ 2)⁻¹ := by linarith
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem cubic_le_artanh {u : ℝ} (hu : u ∈ Set.Ico 0 1) :
    u + u ^ 3 / 3 ≤ Real.artanh u := by
  have h := zp hu.1 hu.2 2
  norm_num [Finset.sum_range_succ] at h
  exact h

end LeanBlast.CourtadeKumar

end OAI

end

-- OAI.InformationTheory.BooleanNoise.EntropyBounds
section

namespace OAI

noncomputable section

open Set Filter Finset
open scoped Topology BigOperators

namespace LeanBlast.CourtadeKumar

def psiSeries (v : ℝ) : ℝ := ∑' k : ℕ, ql k * v ^ (2 * (k + 1))

theorem norm_psiSeries_term_le {v : ℝ} (hv : |v| ≤ 1) (k : ℕ) :
    ‖ql       k * v ^ (2 * (k + 1))‖ ≤ ql       k := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (zL k)]
  exact mul_le_of_le_one_right (zL k)
    (pow_le_one₀ (abs_nonneg v) hv)

theorem summable_psi_closed {v : ℝ} (hv : |v| ≤ 1) :
    Summable (fun k : ℕ => ql k * v ^ (2 * (k + 1))) :=
  Summable.of_norm_bounded summable_psiCoeff (norm_psiSeries_term_le hv)

theorem continuousOn_psiSeries : ContinuousOn psiSeries (Icc (-1) 1) := by
  apply continuousOn_tsum
  · intro k
    fun_prop
  · exact summable_psiCoeff
  · intro k v hv
    exact norm_psiSeries_term_le (abs_le.mpr hv) k

theorem psiSeries_eq_psi {v : ℝ} (hv : |v| ≤ 1) : psiSeries v = psi v := by
  have h : EqOn psiSeries psi (Ioo (-1) 1) := by
    intro x hx
    exact (hasSum_psi (abs_lt.mpr hx)).tsum_eq
  have h' := h.of_subset_closure continuousOn_psiSeries continuous_psi.continuousOn
    Ioo_subset_Icc_self (show Icc (-1 : ℝ) 1 ⊆ closure (Ioo (-1) 1) by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  exact h' (abs_le.mp hv)

theorem hasSum_psi_closed {v : ℝ} (hv : |v| ≤ 1) :
    HasSum (fun k : ℕ => ql       k * v ^ (2 * (k + 1))) (psi v) := by
  rw [← psiSeries_eq_psi hv]
  exact (summable_psi_closed hv).hasSum

theorem hasSum_psiCoeff : HasSum ql       ell := by
  simpa using hasSum_psi_closed (v := 1) (by norm_num)

theorem half_sq_le_psi {v : ℝ} (hv : |v| ≤ 1) : v ^ 2 / 2 ≤ psi v := by
  have h := (summable_psi_closed hv).sum_le_tsum {0} (fun k hk =>
    mul_nonneg (zL k) (Even.pow_nonneg (even_two_mul (k + 1)) v))
  rw [(hasSum_psi_closed hv).tsum_eq] at h
  simpa [psiCoeff_zero, div_eq_mul_inv, mul_comm] using h

theorem psi_le_ell_mul_sq {v : ℝ} (hv : |v| ≤ 1) : psi v ≤ ell * v ^ 2 := by
  have hsq : v ^ 2 ≤ 1 := by
    have h := abs_le.mp hv
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + v by linarith [h.1])]
  apply hasSum_le _ (hasSum_psi_closed hv) (hasSum_psiCoeff.mul_right (v ^ 2))
  intro k
  apply mul_le_mul_of_nonneg_left _ (zL k)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_mul]
  exact mul_le_of_le_one_left (sq_nonneg v) (pow_le_one₀ (sq_nonneg v) hsq)

theorem ell_mul_one_sub_sq_le_entropy {v : ℝ} (hv : |v| ≤ 1) :
    ell * (1 - v ^ 2) ≤ entropy v := by
  have h := psi_le_ell_mul_sq hv
  unfold entropy
  nlinarith

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.MediumCurvature
section

namespace OAI

noncomputable section

open Finset Set
open scoped BigOperators

namespace LeanBlast.CourtadeKumar

def qT (k : ℕ) : ℝ :=
  1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 3)

theorem curvatureNumeratorCoeff_antitone : Antitone qT                      := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold qT
  exact add_le_add (one_div_le_one_div_of_le (by positivity) (by linarith))
    (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem hasSum_artanh_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasSum (fun k : ℕ => (1 / (2 * (k : ℝ) + 1)) * (u ^ 2) ^ k)
      (Real.artanh u / u) := by
  have h := (hasSum_artanh (show |u| < 1 by rwa [abs_of_pos hu0])).div_const u
  convert! h using 1
  ext k
  rw [pow_add, pow_one, ← pow_mul]
  field_simp

theorem hasSum_curvatureNumerator {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasSum (fun k : ℕ => qT k * (u ^ 2) ^ k)
      (((1 + u ^ 2) * Real.artanh u - u) / u ^ 3) := by
  have hA := hasSum_artanh_div hu0 hu1
  have htail := (hasSum_nat_add_iff' 1).mpr hA
  have hB : HasSum (fun k : ℕ => (1 / (2 * (k : ℝ) + 3)) * (u ^ 2) ^ k)
      ((Real.artanh u / u - 1) / u ^ 2) := by
    have hdiv := htail.div_const (u ^ 2)
    convert! hdiv using 1
    · ext k
      simp only [Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      field_simp
      ring
    · simp
  convert! hA.add hB using 1
  · ext k
    unfold qT
    ring
  · field_simp
    ring

theorem curvatureT_lower {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * curvatureT (u ^ 2) ≤ Real.artanh u := by
  have h := zp hu0.le hu1 6
  convert! h using 1
  norm_num [curvatureT, Finset.sum_range_succ]
  ring

theorem curvatureP_upper {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    entropy u ≤ zn         (u ^ 2) := by
  have h := sum_range_psi_le (show |u| < 1 by rwa [abs_of_pos hu0]) 5
  have hs : (∑ k ∈ Finset.range 5, ql k * u ^ (2 * (k + 1))) =
      u ^ 2 / 2 + (u ^ 2) ^ 2 / 12 + (u ^ 2) ^ 3 / 30 +
        (u ^ 2) ^ 4 / 56 + (u ^ 2) ^ 5 / 90 := by
    norm_num [ql, Finset.sum_range_succ]
    ring
  rw [hs] at h
  unfold entropy zn
  linarith [ell_lt_347_div_500]

theorem curvatureNumerator_upper {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (((1 + u ^ 2) * Real.artanh u - u) / u ^ 3) ≤
      curvatureN (u ^ 2) / (1 - u ^ 2) := by
  have hz0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hz1 : u ^ 2 < 1 := by nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
  have hz : 1 - u ^ 2 ≠ 0 := by linarith
  have hA := hasSum_curvatureNumerator hu0 hu1
  have htail := (hasSum_nat_add_iff' 5).mpr hA
  have hgeo := (hasSum_geometric_of_lt_one hz0 hz1).mul_left
    (qT 5 * (u ^ 2) ^ 5)
  have hbound := hasSum_le
    (fun k : ℕ => calc
      qT (k + 5) * (u ^ 2) ^ (k + 5) ≤
          qT 5 * (u ^ 2) ^ (k + 5) :=
        mul_le_mul_of_nonneg_right
          (curvatureNumeratorCoeff_antitone (by omega)) (pow_nonneg hz0 _)
      _ = (qT                      5 * (u ^ 2) ^ 5) * (u ^ 2) ^ k := by
        rw [pow_add]
        ring) htail hgeo
  have hpartial :
      (∑ k ∈ Finset.range 5, qT k * (u ^ 2) ^ k) +
          (qT 5 * (u ^ 2) ^ 5) * (1 - u ^ 2)⁻¹ =
        curvatureN (u ^ 2) / (1 - u ^ 2) := by
    norm_num [qT, Finset.sum_range_succ, curvatureN]
    field_simp
  rw [← hpartial]
  linarith

theorem medium_curvature_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hz : u ^ 2 ≤ (2 / 3 : ℝ)) :
    entropy u ^ 2 * (((1 + u ^ 2) * Real.artanh u - u) /
      ((1 - u ^ 2) ^ 2 * (Real.artanh u) ^ 3)) ≤ 2 / 3 := by
  have hz0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hz1 : 0 < 1 - u ^ 2 := by linarith
  have ht : 0 < Real.artanh u := Real.artanh_pos ⟨hu0, hu1⟩
  have hH : 0 < entropy u := entropy_pos ⟨by linarith, hu1⟩
  have hHP := curvatureP_upper hu0 hu1
  have hP : 0 < zn (u ^ 2) := hH.trans_le hHP
  have hT : 0 < curvatureT (u ^ 2) := by unfold curvatureT; positivity
  have hTl := curvatureT_lower hu0 hu1
  have hN := curvatureNumerator_upper hu0 hu1
  have hnum : (1 + u ^ 2) * Real.artanh u - u ≤
      (curvatureN (u ^ 2) / (1 - u ^ 2)) * u ^ 3 :=
    (div_le_iff₀ (pow_pos hu0 3)).mp hN
  have hu_atanh : u ≤ Real.artanh u := by
    simpa using zp hu0.le hu1 1
  have hnum0 : 0 ≤ (1 + u ^ 2) * Real.artanh u - u := by
    nlinarith [mul_nonneg hz0 ht.le]
  have hsq : entropy u ^ 2 ≤ zn (u ^ 2) ^ 2 :=
    pow_le_pow_left₀ hH.le hHP 2
  have hprod := mul_le_mul hsq hnum hnum0 (sq_nonneg (zn (u ^ 2)))
  have hc := curvatureCertificate_pos hz0 hz
  unfold curvaturePolynomial at hc
  have hc' : 3 * zn (u ^ 2) ^ 2 * curvatureN (u ^ 2) <
      2 * (1 - u ^ 2) ^ 3 * curvatureT (u ^ 2) ^ 3 := by linarith
  have hcert : zn (u ^ 2) ^ 2 *
      ((curvatureN (u ^ 2) / (1 - u ^ 2)) * u ^ 3) <
      (2 / 3 : ℝ) * (1 - u ^ 2) ^ 2 * (u * curvatureT (u ^ 2)) ^ 3 := by
    rw [show zn (u ^ 2) ^ 2 *
        ((curvatureN (u ^ 2) / (1 - u ^ 2)) * u ^ 3) =
        (zn         (u ^ 2) ^ 2 * curvatureN (u ^ 2) * u ^ 3) / (1 - u ^ 2) by ring]
    apply (div_lt_iff₀ hz1).mpr
    have hc'' := mul_lt_mul_of_pos_right hc' (pow_pos hu0 3)
    nlinarith
  have hpow : (u * curvatureT (u ^ 2)) ^ 3 ≤ (Real.artanh u) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hu0.le hT.le) hTl 3
  have hden := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (2 / 3 : ℝ) * (1 - u ^ 2) ^ 2 by positivity)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (pow_pos hz1 2) (pow_pos ht 3))).mpr
  calc
    entropy u ^ 2 * ((1 + u ^ 2) * Real.artanh u - u) ≤
        zn (u ^ 2) ^ 2 *
          ((curvatureN (u ^ 2) / (1 - u ^ 2)) * u ^ 3) := hprod
    _ ≤ (2 / 3 : ℝ) * (1 - u ^ 2) ^ 2 * (u * curvatureT (u ^ 2)) ^ 3 := hcert.le
    _ ≤ (2 / 3 : ℝ) * ((1 - u ^ 2) ^ 2 * (Real.artanh u) ^ 3) := by
      simpa only [mul_assoc] using hden

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.LargeCurvature
section

namespace OAI

noncomputable section

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

theorem large_parameter_gt_81 {u : ℝ} (hu0 : 0 ≤ u) (hu2 : (2 / 3 : ℝ) ≤ u ^ 2) :
    (81 / 100 : ℝ) < u := by
  by_contra h
  have hsq := pow_le_pow_left₀ hu0 (le_of_not_gt h) 2
  norm_num at hsq
  linarith

theorem large_artanh_gt_eleven_tenths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hu2 : (2 / 3 : ℝ) ≤ u ^ 2) : (11 / 10 : ℝ) < Real.artanh u := by
  have hu81 := (large_parameter_gt_81 hu0 hu2).le
  have hpoly : (∑ k ∈ Finset.range 5,
      (81 / 100 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.range 5, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro k _
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 81 / 100) hu81 _) (by positivity)
  have hnum : (11 / 10 : ℝ) < ∑ k ∈ Finset.range 5,
      (81 / 100 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    norm_num [Finset.sum_range_succ]
  exact hnum.trans_le (hpoly.trans (zp hu0 hu1 5))

theorem entropy_eq_large_parameter_form {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    entropy u = (1 - u) * Real.artanh u + Real.log (1 + (1 - u) / (1 + u)) := by
  have hp : 0 < 1 + u := by linarith
  have heq : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
    field_simp
    ring
  rw [heq, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
    zV                ⟨by linarith, hu1⟩]
  unfold entropy psi ell
  ring

theorem large_parameter_polynomial_bound {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ (5 / 11 : ℝ)) :
    (1 / 2 : ℝ) * (1 - y + (1 + y) / 81) * (1 + 10 * y / 9) ^ 2 ≤ 2 / 3 := by
  have hfirst : (1 - y) * (1 + 10 * y / 9) ^ 2 ≤ (13718 / 10935 : ℝ) := by
    have hc : (13718 / 10935 : ℝ) - (1 - y) * (1 + 10 * y / 9) ^ 2 =
        (y - 11 / 30) ^ 2 * ((100 / 81 : ℝ) * y + 460 / 243) := by ring
    have hp : 0 ≤ (y - 11 / 30) ^ 2 * ((100 / 81 : ℝ) * y + 460 / 243) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hsecond : (1 + y) * (1 + 10 * y / 9) ^ 2 / 81 ≤
      (355216 / 8732691 : ℝ) := by
    calc
      _ ≤ (1 + (5 / 11 : ℝ)) * (1 + 10 * (5 / 11 : ℝ) / 9) ^ 2 / 81 := by
        gcongr
      _ = _ := by norm_num
  nlinarith

theorem large_curvature_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hu2 : (2 / 3 : ℝ) ≤ u ^ 2) :
    entropy u ^ 2 * (((1 + u ^ 2) * Real.artanh u - u) /
      ((1 - u ^ 2) ^ 2 * (Real.artanh u) ^ 3)) ≤ 2 / 3 := by
  let t : ℝ := Real.artanh u
  let e : ℝ := (1 - u) / (1 + u)
  let y : ℝ := 1 / (2 * t)
  let R : ℝ := 1 + (1 + e) * y
  let A : ℝ := 1 - y + (1 + y) * e ^ 2
  let Q : ℝ := ((1 + u ^ 2) * t - u) / ((1 - u ^ 2) ^ 2 * t ^ 3)
  have ht11 : (11 / 10 : ℝ) < t := large_artanh_gt_eleven_tenths hu0 hu1 hu2
  have ht : 0 < t := by linarith
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hsq : 0 < 1 - u ^ 2 := by nlinarith [mul_pos hm hp]
  have he0 : 0 ≤ e := div_nonneg hm.le hp.le
  have he1 : e ≤ (1 / 9 : ℝ) := by
    dsimp only [e]
    apply (div_le_iff₀ hp).mpr
    linarith [large_parameter_gt_81 hu0 hu2]
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy1 : y ≤ (5 / 11 : ℝ) := by
    dsimp only [y]
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    linarith
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hA0 : 0 ≤ A := by
    have hy : 0 ≤ 1 - y := by linarith
    dsimp only [A]
    positivity
  have hQ : 0 ≤ Q := by
    apply div_nonneg
    · nlinarith [mul_nonneg (sq_nonneg u) ht.le]
    · positivity
  have hH0 : 0 ≤ entropy u := entropy_nonneg ⟨by linarith, hu1.le⟩
  have hH : entropy u ≤ (1 - u) * t * R := by
    have hlog : Real.log (1 + e) ≤ e := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + e)
      linarith
    have hid : entropy u = (1 - u) * t + Real.log (1 + e) :=
      entropy_eq_large_parameter_form hu0 hu1
    have hr : (1 - u) * t * R = (1 - u) * t + e := by
      dsimp only [R, e, y]
      field_simp [ht.ne', hp.ne']
      ring
    rw [hr, hid]
    linarith
  have hcoef : ((1 - u) * t) ^ 2 * Q = (1 / 2 : ℝ) * A := by
    dsimp only [Q, A, e, y]
    field_simp [ht.ne', hp.ne', hsq.ne']
    ring
  have hRsq : R ^ 2 ≤ (1 + 10 * y / 9) ^ 2 := by
    apply pow_le_pow_left₀ hR0
    dsimp only [R]
    nlinarith [mul_le_mul_of_nonneg_right he1 hy0]
  have hA : A ≤ 1 - y + (1 + y) / 81 := by
    have he2 := pow_le_pow_left₀ he0 he1 2
    have hmul := mul_le_mul_of_nonneg_left he2 (by linarith : 0 ≤ 1 + y)
    dsimp only [A]
    nlinarith
  have hprod : A * R ^ 2 ≤ (1 - y + (1 + y) / 81) * (1 + 10 * y / 9) ^ 2 :=
    mul_le_mul hA hRsq (sq_nonneg R) (hA0.trans hA)
  change entropy u ^ 2 * Q ≤ 2 / 3
  calc
    entropy u ^ 2 * Q ≤ ((1 - u) * t * R) ^ 2 * Q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH0 hH 2) hQ
    _ = (((1 - u) * t) ^ 2 * Q) * R ^ 2 := by ring
    _ = (1 / 2 : ℝ) * (A * R ^ 2) := by rw [hcoef]; ring
    _ ≤ (1 / 2 : ℝ) * ((1 - y + (1 + y) / 81) * (1 + 10 * y / 9) ^ 2) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ 2 / 3 := by simpa only [mul_assoc] using large_parameter_polynomial_bound hy0 hy1

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.CurvatureBounds
section

namespace OAI

noncomputable section

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

def curvatureModel (u t : ℝ) : ℝ :=
  ((1 + u ^ 2) * t - u) / ((1 - u ^ 2) ^ 2 * t ^ 3)

private def smallCoarseBound (z : ℝ) : ℝ :=
  ((4 / 3) + (2 / 3) * (z / (1 - z))) / ((1 - z) ^ 2 * (1 + z / 3) ^ 3)

private theorem smallCoarseBound_lt_ten_sevenths {z : ℝ}
    (hz0 : 0 ≤ z) (hz25 : z ≤ 1 / 25) : smallCoarseBound z < 10 / 7 := by
  have hz1 : 0 < 1 - z := by linarith
  have hratio : z / (1 - z) ≤ 1 / 24 := (div_le_iff₀ hz1).mpr (by linarith)
  have hnum : (4 / 3 : ℝ) + (2 / 3) * (z / (1 - z)) ≤ 49 / 36 := by linarith
  have hzsq : z ^ 2 ≤ 1 / 625 := by
    nlinarith [mul_nonneg hz0 (show 0 ≤ 1 / 25 - z by linarith)]
  have hcube : 1 + z ≤ (1 + z / 3) ^ 3 := by
    nlinarith [sq_nonneg z, pow_nonneg hz0 3]
  have hbase : (599 / 625 : ℝ) ≤ (1 - z) ^ 2 * (1 + z) := by
    nlinarith [pow_nonneg hz0 3]
  have hden : (599 / 625 : ℝ) ≤ (1 - z) ^ 2 * (1 + z / 3) ^ 3 :=
    hbase.trans (mul_le_mul_of_nonneg_left hcube (sq_nonneg _))
  have hden0 : 0 < (1 - z) ^ 2 * (1 + z / 3) ^ 3 := by linarith
  apply (div_lt_iff₀ hden0).mpr
  calc
    (4 / 3 : ℝ) + (2 / 3) * (z / (1 - z)) ≤ 49 / 36 := hnum
    _ < (10 / 7) * (599 / 625) := by norm_num
    _ ≤ (10 / 7) * ((1 - z) ^ 2 * (1 + z / 3) ^ 3) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)

private theorem normalized_small_curvature_le {z a : ℝ}
    (hz0 : 0 < z) (hz25 : z ≤ 1 / 25)
    (hal : 1 + z / 3 ≤ a) (hau : a ≤ 1 + z / (3 * (1 - z))) :
    (((1 + z) * a - 1) / z) / ((1 - z) ^ 2 * a ^ 3) ≤ smallCoarseBound z := by
  have hz1 : 0 < 1 - z := by linarith
  have ha0 : 0 < a := by linarith
  have hnum : ((1 + z) * a - 1) / z ≤ (4 / 3) + (2 / 3) * (z / (1 - z)) := by
    calc
      ((1 + z) * a - 1) / z ≤
          ((1 + z) * (1 + z / (3 * (1 - z))) - 1) / z :=
        div_le_div_of_nonneg_right
          (sub_le_sub_right (mul_le_mul_of_nonneg_left hau (by linarith)) 1) hz0.le
      _ = (4 / 3) + (2 / 3) * (z / (1 - z)) := by
        field_simp [hz0.ne', hz1.ne']
        ring
  have hupper0 : 0 ≤ (4 / 3 : ℝ) + (2 / 3) * (z / (1 - z)) := by positivity
  have hden0 : 0 < (1 - z) ^ 2 * (1 + z / 3) ^ 3 := by positivity
  have hdena0 : 0 < (1 - z) ^ 2 * a ^ 3 := by positivity
  have hdencmp : (1 - z) ^ 2 * (1 + z / 3) ^ 3 ≤ (1 - z) ^ 2 * a ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hal 3) (sq_nonneg _)
  calc
    (((1 + z) * a - 1) / z) / ((1 - z) ^ 2 * a ^ 3) ≤
        ((4 / 3) + (2 / 3) * (z / (1 - z))) / ((1 - z) ^ 2 * a ^ 3) :=
      div_le_div_of_nonneg_right hnum hdena0.le
    _ ≤ smallCoarseBound z := div_le_div_of_nonneg_left hupper0 hden0 hdencmp

theorem curvatureModel_small_of_cubic_bounds {u t : ℝ}
    (hu0 : 0 < u) (hu5 : u ≤ 1 / 5)
    (hl : u + u ^ 3 / 3 ≤ t) (hu : t ≤ u + u ^ 3 / (3 * (1 - u ^ 2))) :
    curvatureModel u t < 1 / ell := by
  have hz0 : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hz25 : u ^ 2 ≤ 1 / 25 := by
    nlinarith [mul_nonneg hu0.le (show 0 ≤ 1 / 5 - u by linarith)]
  have hq : 0 < 1 - u ^ 2 := by linarith
  have ht0 : 0 < t := by nlinarith [pow_pos hu0 3]
  have hal : 1 + u ^ 2 / 3 ≤ t / u := by
    apply (le_div_iff₀ hu0).mpr
    nlinarith
  have hau : t / u ≤ 1 + u ^ 2 / (3 * (1 - u ^ 2)) := by
    apply (div_le_iff₀ hu0).mpr
    calc
      t ≤ u + u ^ 3 / (3 * (1 - u ^ 2)) := hu
      _ = (1 + u ^ 2 / (3 * (1 - u ^ 2))) * u := by ring
  have he : curvatureModel u t =
      (((1 + u ^ 2) * (t / u) - 1) / u ^ 2) / ((1 - u ^ 2) ^ 2 * (t / u) ^ 3) := by
    unfold curvatureModel
    field_simp [hu0.ne', ht0.ne', hq.ne']
  rw [he]
  exact (normalized_small_curvature_le hz0 hz25 hal hau).trans_lt
    ((smallCoarseBound_lt_ten_sevenths hz0.le hz25).trans ten_sevenths_lt_inv_ell)

theorem curvatureModel_artanh_small {u : ℝ} (hu0 : 0 < u) (hu5 : u ≤ 1 / 5) :
    curvatureModel u (Real.artanh u) < 1 / ell := by
  have hu : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu0.le, by linarith⟩
  exact curvatureModel_small_of_cubic_bounds hu0 hu5
    (cubic_le_artanh hu) (artanh_le_cubic_tail hu)

theorem rSecondDeriv_le_inv_ell {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s0) :
    qk           s ≤ 1 / ell := by
  by_cases hs_zero : s = 0
  · subst s
    rw [rSecondDeriv_zero]
    exact (show (4 / 3 : ℝ) < 10 / 7 by norm_num).trans ten_sevenths_lt_inv_ell |>.le
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have hsell : s < ell := hs.trans_lt s0_lt_ell
    have hu := zc ⟨hsp, hsell⟩
    have hu5 : psiInv s ≤ 1 / 5 := by
      apply (strictMonoOn_psi.le_iff_le ⟨hu.1.le, hu.2.le⟩ (by norm_num)).mp
      rw [psi_psiInv hs0 hsell]
      exact hs
    change (if s ≤ 0 then 4 / 3 else curvatureModel (psiInv s) (Real.artanh (psiInv s))) ≤ _
    rw [if_neg (not_le.mpr hsp)]
    exact (curvatureModel_artanh_small hu.1 hu5).le

theorem entropy_curvature_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    entropy u ^ 2 * curvatureModel u (Real.artanh u) ≤ 2 / 3 := by
  by_cases hz : u ^ 2 ≤ 2 / 3
  · exact medium_curvature_bound hu0 hu1 hz
  · exact large_curvature_bound hu0.le hu1 (le_of_not_ge hz)

theorem inverseEntropy_curvature_bound {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) ell) :
    (ell - s) ^ 2 * qk           s ≤ 2 / 3 := by
  have hu := zc hs
  have h := entropy_curvature_bound hu.1 hu.2
  rw [qk, if_neg (not_le.mpr hs.1)]
  simpa only [entropy, psi_psiInv hs.1.le hs.2, curvatureModel] using h

theorem L_curvature_bound {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) ell) :
    x ^ 2 * qk           (ell - x) ≤ 2 / 3 := by
  have hs : ell - x ∈ Ioo (0 : ℝ) ell := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [sub_sub_cancel] using inverseEntropy_curvature_bound hs

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.LRegularity
section

namespace OAI

noncomputable section

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

def LSecondDeriv (x : ℝ) : ℝ :=
  if x < ell then qk (ell - x) else 0

theorem zK                       {x : ℝ} (hx : ell ≤ x) : LDeriv x = 0 := by
  simp [LDeriv, not_lt.mpr hx]

theorem LSecondDeriv_eq_zero_of_ell_le {x : ℝ} (hx : ell ≤ x) : LSecondDeriv x = 0 := by
  simp [LSecondDeriv, not_lt.mpr hx]

private theorem L_eq_rGap_on_left {x : ℝ} (hx : x ∈ Ioc 0 ell) :
    L x = rGap (ell - x) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact L_eq_rGap ⟨hx.1, hlt⟩
  · simp [L]

private theorem LDeriv_eq_formula_on_left {x : ℝ} (hx : x ∈ Ioc 0 ell) :
    LDeriv x = 2 - rDeriv (ell - x) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact if_pos ⟨hx.1, hlt⟩
  · simp [LDeriv]

private theorem L_join_neighborhood : Ioc (0 : ℝ) ell ∪ Ici ell ∈ 𝓝 ell := by
  apply mem_of_superset (Ioi_mem_nhds ell_pos)
  intro x hx
  rcases le_total x ell with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

theorem hasDerivAt_L_of_gt {x : ℝ} (hx : ell < x) :
    HasDerivAt L (LDeriv x) x := by
  have he : L =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact zs (le_of_lt hy)
  rw [zK hx.le]
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he

theorem hasDerivAt_LDeriv_of_gt {x : ℝ} (hx : ell < x) :
    HasDerivAt LDeriv 0 x := by
  have he : LDeriv =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact zK (le_of_lt hy)
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he

theorem hasDerivAt_LDeriv {x : ℝ} (hx : 0 < x) (hne : x ≠ ell) :
    HasDerivAt LDeriv (LSecondDeriv x) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [LSecondDeriv, if_pos hlt] using hasDerivAt_LDeriv_of_lt ⟨hx, hlt⟩
  · rw [LSecondDeriv_eq_zero_of_ell_le hgt.le]
    exact hasDerivAt_LDeriv_of_gt hgt

theorem hasDerivAt_L_at_ell : HasDerivAt L (LDeriv ell) ell := by
  have hleft0 : HasDerivWithinAt (fun x : ℝ => rGap (ell - x)) 0 (Ioc 0 ell) ell := by
    convert! hasDerivWithinAt_rGap_zero.comp_of_eq ell
      ((hasDerivAt_id ell).const_sub ell).hasDerivWithinAt
      (show MapsTo (fun x : ℝ => ell - x) (Ioc 0 ell) (Ici 0) from
        fun x hx => sub_nonneg.mpr hx.2) (by simp) using 1
    simp
  have hleft : HasDerivWithinAt L 0 (Ioc 0 ell) ell :=
    hleft0.congr (fun _ hx => L_eq_rGap_on_left hx) (by simp [L])
  have hright : HasDerivWithinAt L 0 (Ici ell) ell :=
    (hasDerivAt_const ell (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hx => zs hx) (zs le_rfl)
  simpa only [zK (le_refl ell)] using
    (hleft.union hright).hasDerivAt L_join_neighborhood

theorem hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt L (LDeriv x) x := by
  rcases lt_trichotomy x ell with hlt | rfl | hgt
  · exact hasDerivAt_L_of_lt ⟨hx, hlt⟩
  · exact hasDerivAt_L_at_ell
  · exact hasDerivAt_L_of_gt hgt

theorem continuousAt_LDeriv_at_ell : ContinuousAt LDeriv ell := by
  have hr : ContinuousWithinAt rDeriv (Ico 0 ell) 0 :=
    continuousOn_rDeriv 0 ⟨le_rfl, ell_pos⟩
  have hcomp : ContinuousWithinAt (fun x : ℝ => rDeriv (ell - x)) (Ioc 0 ell) ell := by
    exact hr.comp_of_eq
      ((continuous_const.sub continuous_id).continuousWithinAt :
        ContinuousWithinAt (fun x : ℝ => ell - x) (Ioc 0 ell) ell)
      (show MapsTo (fun x : ℝ => ell - x) (Ioc 0 ell) (Ico 0 ell) from
        fun x hx => ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩) (by simp)
  have hleft : ContinuousWithinAt LDeriv (Ioc 0 ell) ell :=
    (continuousWithinAt_const.sub hcomp).congr
      (fun _ hx => LDeriv_eq_formula_on_left hx) (by simp [LDeriv])
  have hright : ContinuousWithinAt LDeriv (Ici ell) ell :=
    continuousWithinAt_const.congr (fun _ hx => zK hx)
      (zK le_rfl)
  exact (hleft.union hright).continuousAt L_join_neighborhood

theorem continuousOn_LDeriv : ContinuousOn LDeriv (Ioi 0) := by
  intro x hx
  by_cases hxe : x = ell
  · subst x
    exact continuousAt_LDeriv_at_ell.continuousWithinAt
  · exact (hasDerivAt_LDeriv hx hxe).continuousAt.continuousWithinAt

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.LShape
section

namespace OAI

noncomputable section

open Set

namespace LeanBlast.CourtadeKumar

theorem L_eq_rGap_max {x : ℝ} (hx : 0 < x) :
    L x = rGap (max (ell - x) 0) := by
  by_cases hxl : x < ell
  · rw [L_eq_rGap ⟨hx, hxl⟩, max_eq_left (sub_nonneg.mpr hxl.le)]
  · rw [zs (le_of_not_gt hxl),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hxl)), rGap_zero]

theorem qY {x : ℝ} (hx : 0 < x) :
    max (ell - x) 0 ∈ Ico 0 ell := by
  exact ⟨le_max_right _ _, max_lt (by linarith) ell_pos⟩

theorem L_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ L x := by
  rw [L_eq_rGap_max hx]
  exact rGap_nonneg (qY hx).1 (qY hx).2

theorem antitoneOn_L : AntitoneOn L (Ioi 0) := by
  intro x hx y hy hxy
  rw [L_eq_rGap_max hx, L_eq_rGap_max hy]
  exact monotoneOn_rGap (qY hy) (qY hx)
    (max_le_max (sub_le_sub_left hxy ell) le_rfl)

theorem convexOn_L : ConvexOn ℝ (Ioi 0) L := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 < a * x + b * y := by
    simpa only [smul_eq_mul, mem_Ioi] using (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have hsum : a * max (ell - x) 0 + b * max (ell - y) 0 ∈ Ico 0 ell := by
    simpa only [smul_eq_mul] using
      (convex_Ico (0 : ℝ) ell) (qY hx)
        (qY hy) ha hb hab
  have hmax : max (ell - (a * x + b * y)) 0 ≤
      a * max (ell - x) 0 + b * max (ell - y) 0 := by
    apply max_le
    · calc
        ell - (a * x + b * y) = a * (ell - x) + b * (ell - y) := by
          nlinarith [congrArg (fun t : ℝ => t * ell) hab]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _))
  simp only [smul_eq_mul]
  rw [L_eq_rGap_max hz, L_eq_rGap_max hx, L_eq_rGap_max hy]
  exact (monotoneOn_rGap (qY hz) hsum hmax).trans
    (convexOn_rGap.2 (qY hx) (qY hy)
      ha hb hab)

theorem L_tangent_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    L x + LDeriv x * (y - x) ≤ L y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := convexOn_L.le_slope_of_hasDerivAt hx hy hxy (hasDerivAt_L hx)
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hs
    linarith
  · simp
  · have hs := convexOn_L.slope_le_of_hasDerivAt hy hx hyx (hasDerivAt_L hx)
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hyx)).mp hs
    nlinarith

theorem L_support : ∀ x, 0 < x → ∀ y, 0 < y →
    L x + LDeriv x * (y - x) ≤ L y :=
  fun _ hx _ hy => L_tangent_le hx hy

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.SemigroupFlow
section

namespace OAI

noncomputable section

open scoped BigOperators Topology
open Filter

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

def qP (F : Cube n → ℝ) (t : ℝ) : Cube n → ℝ :=
  qB (Real.exp (-t)) F

private theorem noiseKernel_flip_derivative_term (u : ℝ)
    (x y : Cube n) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i,
      if x j = y j then (1 + u) / 2 else (1 - u) / 2) *
      (if x i = y i then -u / 2 else u / 2) =
        -((qS          u x y - qS          u (flip i x) y) / 2) := by
  have hrest : (∏ j ∈ Finset.univ.erase i,
      if (flip i x) j = y j then (1 + u) / 2 else (1 - u) / 2) =
      ∏ j ∈ Finset.univ.erase i,
        if x j = y j then (1 + u) / 2 else (1 - u) / 2 := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp only [flip, LeanBlast.GotsmanLinial.flip, Function.update_of_ne hji]
  rw [noiseKernel_split_coord u x y i, noiseKernel_split_coord u (flip i x) y i, hrest]
  cases hx : x i <;> cases hy : y i <;>
    simp [flip, LeanBlast.GotsmanLinial.flip, hx] <;> ring

private theorem hasDerivAt_noise_factor (x y : Cube n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      if x i = y i then (1 + Real.exp (-s)) / 2 else (1 - Real.exp (-s)) / 2)
      (if x i = y i then -Real.exp (-t) / 2 else Real.exp (-t) / 2) t := by
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  by_cases hxy : x i = y i
  · simp only [if_pos hxy]
    exact (hu.const_add 1).div_const 2
  · simp only [if_neg hxy]
    simpa using (hu.const_sub 1).div_const 2

theorem hasDerivAt_noiseKernel_flow (x y : Cube n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => qS (Real.exp (-s)) x y)
      (-(∑ i : Fin n,
        (qS (Real.exp (-t)) x y -
          qS          (Real.exp (-t)) (flip i x) y) / 2)) t := by
  have h := HasDerivAt.fun_finsetProd
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hasDerivAt_noise_factor x y i t)
  convert! h using 1
  simp only [smul_eq_mul, noiseKernel_flip_derivative_term, Finset.sum_neg_distrib]

theorem cubeDerivative_noiseOperator (u : ℝ) (F : Cube n → ℝ)
    (i : Fin n) (x : Cube n) :
    qo i (qB u F) x =
      ∑ y, ((qS          u x y - qS          u (flip i x) y) / 2) * F y := by
  simp [qo, qB, sub_div, sub_mul,
    div_mul_eq_mul_div, Finset.sum_sub_distrib, Finset.sum_div]

theorem hasDerivAt_noiseFlow (F : Cube n → ℝ) (t : ℝ) (x : Cube n) :
    HasDerivAt (fun s : ℝ => qP F s x)
      (-(∑ i : Fin n, qo             i (qP        F t) x)) t := by
  have h := HasDerivAt.fun_sum
    (fun y (_ : y ∈ (Finset.univ : Finset (Cube n))) =>
      (hasDerivAt_noiseKernel_flow x y t).mul_const (F y))
  convert! h using 1
  simp only [qP, cubeDerivative_noiseOperator, neg_mul,
    Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_comm

theorem continuous_noiseFlow (F : Cube n → ℝ) (x : Cube n) :
    Continuous (fun t : ℝ => qP        F t x) := by
  exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_noiseFlow F t x).continuousAt

@[simp]
theorem noiseFlow_zero (F : Cube n → ℝ) : qP        F 0 = F := by
  funext x
  simp [qP]

theorem cubeAverage_noiseFlow (F : Cube n → ℝ) (t : ℝ) :
    cubeAverage (qP F t) = cubeAverage F :=
  zB _ _

theorem qw (F : Cube n → ℝ) (hF : qJ F)
    (hnc : ∃ x y, F x ≠ F y) {t : ℝ} (ht : 0 < t) :
    qI         (qP        F t) := by
  apply noiseOperator_isInterior (Real.exp_pos _).le _ hF hnc
  rw [Real.exp_lt_one_iff]
  linarith

theorem isIncreasing_noiseFlow (F : Cube n → ℝ) (hF : qR F)
    {t : ℝ} (ht : 0 ≤ t) : qR           (qP        F t) := by
  apply isIncreasing_noiseOperator ⟨(Real.exp_pos _).le, ?_⟩ hF
  rw [Real.exp_le_one_iff]
  linarith

theorem qx
    (F : Cube n → ℝ) (t : ℝ) (hinterior : qI (qP F t)) :
    HasDerivAt (fun s : ℝ => qD (qP F s))
      (qO          (qP        F t)) t := by
  have h := (HasDerivAt.fun_sum
    (fun x (_ : x ∈ (Finset.univ : Finset (Cube n))) =>
      (hasDerivAt_entropy (hinterior x)).comp t (hasDerivAt_noiseFlow F t x))).div_const
      ((2 : ℝ) ^ n)
  convert! h using 1
  simp only [qO, cubeAverage, neg_mul_neg, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_comm

theorem hasDerivAt_entropyAverage_noiseFlow
    (F : Cube n → ℝ) (hF : qJ F) (hnc : ∃ x y, F x ≠ F y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => qD (qP F s))
      (qO (qP F t)) t :=
  qx F t (qw F hF hnc ht)

theorem hasDerivAt_informationDeficit_noiseFlow_of_isInterior
    (F : Cube n → ℝ) (t : ℝ) (hinterior : qI (qP F t)) :
    HasDerivAt (fun s : ℝ => qA (qP F s))
      (-qO          (qP        F t)) t := by
  simpa only [qA, cubeAverage_noiseFlow] using
    (qx F t hinterior).const_sub
      (entropy (cubeAverage F))

theorem zb
    (F : Cube n → ℝ) (hF : qJ F) (hnc : ∃ x y, F x ≠ F y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => qA (qP F s))
      (-qO (qP F t)) t :=
  hasDerivAt_informationDeficit_noiseFlow_of_isInterior F t (qw F hF hnc ht)

theorem zu (F : Cube n → ℝ) :
    Continuous (fun t : ℝ => qD             (qP        F t)) := by
  apply Continuous.div_const
  exact continuous_finsetSum _ fun x _ => continuous_entropy.comp (continuous_noiseFlow F x)

theorem continuous_informationDeficit_noiseFlow (F : Cube n → ℝ) :
    Continuous (fun t : ℝ => qA                 (qP        F t)) := by
  simp only [qA, cubeAverage_noiseFlow]
  exact continuous_const.sub (zu F)

theorem entropyAverage_eq_zero_of_signValued (F : Cube n → ℝ) (hF : qJ F) :
    qD             F = 0 := by
  have hzero : ∀ x, entropy (F x) = 0 := by
    intro x
    rcases hF x with h | h <;> rw [h] <;> simp
  simp only [qD, cubeAverage, hzero, Finset.sum_const_zero, zero_div]

theorem tendsto_entropyAverage_noiseFlow_zero
    (F : Cube n → ℝ) (hF : qJ F) :
    Tendsto (fun t : ℝ => qD             (qP        F t)) (𝓝 0) (𝓝 0) := by
  simpa only [noiseFlow_zero, entropyAverage_eq_zero_of_signValued F hF] using
    (zu F).continuousAt.tendsto (x := 0)

theorem tendsto_entropyAverage_noiseFlow_zero_right
    (F : Cube n → ℝ) (hF : qJ F) :
    Tendsto (fun t : ℝ => qD (qP F t)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_entropyAverage_noiseFlow_zero F hF).mono_left nhdsWithin_le_nhds

theorem entropyAverage_noiseFlow_pos
    (F : Cube n → ℝ) (hF : qJ F) (hnc : ∃ x y, F x ≠ F y)
    {t : ℝ} (ht : 0 < t) : 0 < qD             (qP        F t) := by
  apply div_pos _ (qi n)
  exact Finset.sum_pos
    (fun x _ => entropy_pos (qw F hF hnc ht x)) Finset.univ_nonempty

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.CubeSplits
section

namespace OAI

open scoped BigOperators

noncomputable section

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

def cubeSplitEquiv (n : ℕ) : Bool × Cube n ≃ Cube (n + 1) where
  toFun z := Fin.cases z.1 z.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv z := by cases z; rfl
  right_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem sum_cube_split (g : Cube (n + 1) → ℝ) :
    (∑ x, g x) = (∑ x, restrict g true x) + ∑ x, restrict g false x := by
  rw [← (cubeSplitEquiv n).sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem zi (g : Cube (n + 1) → ℝ) :
    cubeAverage g = (cubeAverage (restrict g true) + cubeAverage (restrict g false)) / 2 := by
  unfold cubeAverage
  rw [sum_cube_split, pow_succ]
  have hN : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (qi n)
  field_simp

theorem cubeAverage_div (g : Cube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => g x / c) = cubeAverage g / c := by
  simp only [cubeAverage, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

theorem cubeAverage_half_sum (g h : Cube n → ℝ) :
    cubeAverage (fun x => (g x + h x) / 2) = (cubeAverage g + cubeAverage h) / 2 := by
  rw [cubeAverage_div, zo]

theorem cubeAverage_split_pair (g : Cube (n + 1) → ℝ) :
    cubeAverage g = cubeAverage (fun x => (restrict g true x + restrict g false x) / 2) := by
  rw [cubeAverage_half_sum, zi]

@[simp] theorem pairMean_add_halfDifference (g : Cube (n + 1) → ℝ) (x : Cube n) :
    pairMean g x + qE                 g x = restrict g true x := by
  unfold pairMean qE
  ring

@[simp] theorem pairMean_sub_halfDifference (g : Cube (n + 1) → ℝ) (x : Cube n) :
    pairMean g x - qE                 g x = restrict g false x := by
  unfold pairMean qE
  ring

@[simp] theorem cubeAverage_pairMean (g : Cube (n + 1) → ℝ) :
    cubeAverage (pairMean g) = cubeAverage g := by
  exact (cubeAverage_split_pair g).symm

theorem zZ (g : Cube (n + 1) → ℝ) :
    cubeAverage (qE g) =
      (cubeAverage (restrict g true) - cubeAverage (restrict g false)) / 2 := by
  unfold qE
  rw [cubeAverage_div, qp]

theorem cubeAverage_pairMean_add_halfDifference (g : Cube (n + 1) → ℝ) :
    cubeAverage (pairMean g) + cubeAverage (qE g) =
      cubeAverage (restrict g true) := by
  rw [cubeAverage_pairMean, zi, zZ]
  ring

theorem cubeAverage_pairMean_sub_halfDifference (g : Cube (n + 1) → ℝ) :
    cubeAverage (pairMean g) - cubeAverage (qE g) =
      cubeAverage (restrict g false) := by
  rw [cubeAverage_pairMean, zi, zZ]
  ring

theorem entropyAverage_split (g : Cube (n + 1) → ℝ) :
    qD             g = (qD             (restrict g true) + qD             (restrict g false)) / 2 := by
  exact zi (fun x => entropy (g x))

theorem cubeAverage_pairEntropyGap (g : Cube (n + 1) → ℝ) :
    cubeAverage (fun x => qC (pairMean g x) (qE g x)) =
      qD             (pairMean g) - qD             g := by
  simp only [qC, pairMean_add_halfDifference, pairMean_sub_halfDifference]
  rw [qp, cubeAverage_div, zo]
  change qD (pairMean g) -
    (qD (restrict g true) + qD (restrict g false)) / 2 = _
  rw [← entropyAverage_split]

theorem informationDeficit_split (g : Cube (n + 1) → ℝ) :
    (qA (restrict g true) + qA (restrict g false)) / 2 =
      qA g - qC (cubeAverage (pairMean g))
        (cubeAverage (qE                 g)) := by
  rw [qC, cubeAverage_pairMean_add_halfDifference,
    cubeAverage_pairMean_sub_halfDifference, cubeAverage_pairMean]
  simp only [qA]
  rw [entropyAverage_split]
  ring

theorem informationDeficit_eq_pairMean_add (g : Cube (n + 1) → ℝ) :
    qA g = qA (pairMean g) +
      cubeAverage (fun x => qC             (pairMean g x) (qE                 g x)) := by
  rw [cubeAverage_pairEntropyGap]
  simp only [qA, cubeAverage_pairMean]
  ring

theorem meanVariance_split (g : Cube (n + 1) → ℝ) :
    (qF (restrict g true) + qF (restrict g false)) / 2 =
      qF           g - (cubeAverage (qE                 g)) ^ 2 := by
  simp only [qF]
  rw [zi, zZ]
  ring

theorem flip_zero_cases (b : Bool) (x : Cube n) :
    flip (0 : Fin (n + 1)) (Fin.cases b x) = Fin.cases (!b) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flip, LeanBlast.GotsmanLinial.flip]
  · simp [flip, LeanBlast.GotsmanLinial.flip]

theorem flip_succ_cases (i : Fin n) (b : Bool) (x : Cube n) :
    flip i.succ (Fin.cases b x) = Fin.cases b (flip i x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have h0 : (0 : Fin (n + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
    simp [flip, LeanBlast.GotsmanLinial.flip, h0]
  · by_cases hki : k = i
    · subst k
      simp [flip, LeanBlast.GotsmanLinial.flip]
    · simp [flip, LeanBlast.GotsmanLinial.flip, hki]

theorem cubeAverage_first_coordinate_energy (g : Cube (n + 1) → ℝ) :
    cubeAverage (fun x => Real.artanh (g x) * qo 0 g x) =
      cubeAverage (fun x => qL              (pairMean g x) (qE                 g x)) := by
  rw [cubeAverage_split_pair]
  congr 1
  funext x
  simp only [restrict, qo, flip_zero_cases, Bool.not_true, Bool.not_false]
  rw [qL, pairMean_add_halfDifference, pairMean_sub_halfDifference]
  dsimp only [qE, restrict]
  ring

theorem cubeAverage_succ_coordinate_energy (g : Cube (n + 1) → ℝ) (i : Fin n) :
    cubeAverage (fun x => Real.artanh (g x) * qo i.succ g x) =
      (cubeAverage (fun x => Real.artanh (restrict g true x) * qo i (restrict g true) x) +
        cubeAverage (fun x => Real.artanh (restrict g false x) * qo             i (restrict g false) x)) / 2 := by
  have hr (b : Bool) :
      restrict (fun x => Real.artanh (g x) * qo i.succ g x) b =
        (fun x => Real.artanh (restrict g b x) * qo             i (restrict g b) x) := by
    funext x
    simp only [restrict, qo, flip_succ_cases]
  rw [zi, hr true, hr false]

theorem dissipation_split (g : Cube (n + 1) → ℝ) :
    qO g = (qO (restrict g true) + qO (restrict g false)) / 2 +
      cubeAverage (fun x => qL              (pairMean g x) (qE                 g x)) := by
  simp only [qO]
  rw [Fin.sum_univ_succ, cubeAverage_first_coordinate_energy]
  simp_rw [cubeAverage_succ_coordinate_energy]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  ring

theorem qI.restrict {g : Cube (n + 1) → ℝ} (hg : qI g) (b : Bool) :
    qI         (LeanBlast.CourtadeKumar.restrict g b) := by
  intro x
  exact hg (Fin.cases b x)

theorem qI.pairMean {g : Cube (n + 1) → ℝ} (hg : qI g) :
    qI         (LeanBlast.CourtadeKumar.pairMean g) := by
  intro x
  have h1 := hg.restrict true x
  have h0 := hg.restrict false x
  dsimp only [LeanBlast.CourtadeKumar.pairMean]
  constructor <;> linarith

theorem qI.pairDomain {g : Cube (n + 1) → ℝ} (hg : qI g) :
    ∀ x, |LeanBlast.CourtadeKumar.pairMean g x| + |qE                 g x| < 1 := by
  intro x
  have h1 := hg.restrict true x
  have h0 := hg.restrict false x
  have hsum := pairMean_add_halfDifference g x
  have hsub := pairMean_sub_halfDifference g x
  rcases le_total 0 (LeanBlast.CourtadeKumar.pairMean g x) with ha | ha <;>
    rcases le_total 0 (qE g x) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith

def zN (g : Cube n → ℝ) : ℝ :=
  cubeAverage (fun x => (g x - cubeAverage g) ^ 2)

theorem cubeVariance_nonneg (g : Cube n → ℝ) : 0 ≤ zN g :=
  cubeAverage_nonneg fun _ => sq_nonneg _

theorem cubeVariance_eq (g : Cube n → ℝ) :
    zN           g = cubeAverage (fun x => (g x) ^ 2) - (cubeAverage g) ^ 2 := by
  unfold zN
  have heq : (fun x => (g x - cubeAverage g) ^ 2) =
      (fun x => (g x) ^ 2 - (2 * cubeAverage g) * g x + (cubeAverage g) ^ 2) := by
    funext x
    ring
  rw [heq, zo, qp, cubeAverage_smul, cubeAverage_const]
  ring

theorem zF (g : Cube n → ℝ) :
    cubeAverage (fun x => 1 - (g x) ^ 2) = qF           g - zN           g := by
  rw [qp, cubeAverage_const, cubeVariance_eq]
  unfold qF
  ring

theorem cubeAverage_dim_zero (g : Cube 0 → ℝ) :
    cubeAverage g = g (fun i => Fin.elim0 i) := by
  have heq : g = fun _ => g (fun i => Fin.elim0 i) := by
    funext x
    congr 1
    exact Subsingleton.elim _ _
  rw [heq, cubeAverage_const]

@[simp] theorem informationDeficit_dim_zero (g : Cube 0 → ℝ) : qA                 g = 0 := by
  simp only [qA, qD, cubeAverage_dim_zero]
  ring

@[simp] theorem dissipation_dim_zero (g : Cube 0 → ℝ) : qO          g = 0 := by
  simp [qO]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.KRegularity
section

namespace OAI

open Set Filter
open scoped Topology

namespace LeanBlast.CourtadeKumar

theorem hasDerivAt_tangent_extension (F : ℝ → ℝ) {c d : ℝ}
    (hF : HasDerivAt F d c) :
    HasDerivAt (fun s => if s ≤ c then F s else F c + d * (s - c)) d c := by
  let T : ℝ → ℝ := fun s => if s ≤ c then F s else F c + d * (s - c)
  have hleft : HasDerivWithinAt T d (Iic c) c := by
    apply hF.hasDerivWithinAt.congr
    · intro s hs
      change s ≤ c at hs
      simp only [T, if_pos hs]
    · simp [T]
  have hline : HasDerivAt (fun s : ℝ => F c + d * (s - c)) d c := by
    convert! (((hasDerivAt_id c).sub_const c).const_mul d).const_add (F c) using 1
    ring
  have hright : HasDerivWithinAt T d (Ici c) c := by
    apply hline.hasDerivWithinAt.congr
    · intro s hs
      change c ≤ s at hs
      rcases hs.eq_or_lt with rfl | hs
      · simp [T]
      · simp [T, not_le.mpr hs]
    · simp [T]
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

theorem clamp_nonexpansive (c x y : ℝ) :
    |min (max x 0) c - min (max y 0) c| ≤ |x - y| := by
  have h : LipschitzWith 1 (fun s : ℝ => min (max s 0) c) :=
    (LipschitzWith.id.max_const 0).min_const c
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

theorem K_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : K s = 0 := by simp [K, hs]

theorem KDeriv_eq_clamp (s : ℝ) :
    KDeriv s = rDeriv (min (max s 0) s0) - 2 := by
  by_cases hs : s ≤ 0
  · simp [KDeriv, hs, min_eq_left s0_pos.le]
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    by_cases hsc : s ≤ s0
    · simp [KDeriv, hs, hsc, max_eq_left hs0]
    · simp [KDeriv, hs, hsc, max_eq_left hs0, min_eq_right (le_of_not_ge hsc)]

theorem K_eq_rGap_nonneg {s : ℝ} (hs : 0 ≤ s) (hsc : s ≤ s0) : K s = rGap s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · exact K_eq_rGap hs hsc

theorem clamp_mem_inverse_domain (s : ℝ) : min (max s 0) s0 ∈ Ico 0 ell :=
  ⟨le_min (le_max_right s 0) s0_pos.le, (min_le_right _ _).trans_lt s0_lt_ell⟩

theorem hasDerivAt_K_pos {s : ℝ} (hs : 0 < s) : HasDerivAt K (KDeriv s) s := by
  by_cases hsc : s < s0
  · have he : K =ᶠ[𝓝 s] rGap := by
      filter_upwards [Ioo_mem_nhds hs hsc] with t ht
      exact K_eq_rGap ht.1 ht.2.le
    have hKd : KDeriv s = rDeriv s - 2 := by simp [KDeriv, not_le.mpr hs, hsc.le]
    rw [hKd]
    exact (hasDerivAt_rGap ⟨hs, hsc.trans s0_lt_ell⟩).congr_of_eventuallyEq he
  · have hsc' : s0 ≤ s := le_of_not_gt hsc
    rcases hsc'.eq_or_lt with rfl | hsc'
    · have hjoin := hasDerivAt_tangent_extension rGap (hasDerivAt_rGap ⟨s0_pos, s0_lt_ell⟩)
      have he : K =ᶠ[𝓝 s0]
          (fun t => if t ≤ s0 then rGap t else rGap s0 + (rDeriv s0 - 2) * (t - s0)) := by
        filter_upwards [Ioi_mem_nhds s0_pos] with t ht
        change 0 < t at ht
        simp only [K, if_neg (not_le.mpr ht)]
      have hKd : KDeriv s0 = rDeriv s0 - 2 := by simp [KDeriv, not_le.mpr s0_pos]
      rw [hKd]
      exact hjoin.congr_of_eventuallyEq he
    · have hline : HasDerivAt
          (fun t : ℝ => rGap s0 + (rDeriv s0 - 2) * (t - s0)) (rDeriv s0 - 2) s := by
        convert! (((hasDerivAt_id s).sub_const s0).const_mul (rDeriv s0 - 2)).const_add
          (rGap s0) using 1
        ring
      have he : K =ᶠ[𝓝 s]
          (fun t => rGap s0 + (rDeriv s0 - 2) * (t - s0)) := by
        filter_upwards [Ioi_mem_nhds hsc'] with t ht
        exact K_eq_tangent (s0_pos.trans ht) ht.le
      have hKd : KDeriv s = rDeriv s0 - 2 := by
        simp [KDeriv, not_le.mpr hs, not_le.mpr hsc']
      rw [hKd]
      exact hline.congr_of_eventuallyEq he

theorem zh
    (hzero : HasDerivWithinAt rGap 0 (Ici 0) 0) : HasDerivAt K 0 0 := by
  have hleft : HasDerivWithinAt K 0 (Iic 0) 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
    · intro s hs
      exact K_eq_zero_of_nonpos hs
    · simp
  have hright : HasDerivWithinAt K 0 (Ici 0) 0 := by
    apply hzero.congr_of_eventuallyEq
    · have hnear : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, s < s0 :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds s0_pos)
      filter_upwards [self_mem_nhdsWithin, hnear] with s hs hs0
      exact K_eq_rGap_nonneg hs hs0.le
    · simp
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

theorem KDeriv_monotone_of_rDeriv
    (hmono : MonotoneOn rDeriv (Ico 0 ell)) : Monotone KDeriv := by
  intro x y hxy
  rw [KDeriv_eq_clamp, KDeriv_eq_clamp]
  exact sub_le_sub_right
    (hmono (clamp_mem_inverse_domain x) (clamp_mem_inverse_domain y)
      (min_le_min_right s0 (max_le_max_right 0 hxy))) 2

theorem KDeriv_lipschitz_of_rDeriv {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Icc (0 : ℝ) s0, ∀ y ∈ Icc (0 : ℝ) s0,
      |rDeriv x - rDeriv y| ≤ C * |x - y|) (x y : ℝ) :
    |KDeriv x - KDeriv y| ≤ C * |x - y| := by
  rw [KDeriv_eq_clamp, KDeriv_eq_clamp]
  have hx : min (max x 0) s0 ∈ Icc (0 : ℝ) s0 :=
    ⟨le_min (le_max_right x 0) s0_pos.le, min_le_right _ _⟩
  have hy : min (max y 0) s0 ∈ Icc (0 : ℝ) s0 :=
    ⟨le_min (le_max_right y 0) s0_pos.le, min_le_right _ _⟩
  rw [show rDeriv (min (max x 0) s0) - 2 - (rDeriv (min (max y 0) s0) - 2) =
    rDeriv (min (max x 0) s0) - rDeriv (min (max y 0) s0) by ring]
  exact (hbound _ hx _ hy).trans
    (mul_le_mul_of_nonneg_left (clamp_nonexpansive s0 x y) hC)

theorem rDeriv_increment_le_of_continuous
    (hcont : ContinuousOn rDeriv (Icc 0 s0))
    {x y : ℝ} (hx : x ∈ Icc 0 s0) (hy : y ∈ Icc 0 s0) (hxy : x ≤ y) :
    rDeriv y - rDeriv x ≤ (1 / ell) * (y - x) := by
  have hdiff : DifferentiableOn ℝ rDeriv (interior (Icc 0 s0)) := by
    intro s hs
    have hsi : s ∈ Ioo 0 s0 := by simpa only [interior_Icc] using hs
    exact (zE ⟨hsi.1, hsi.2.trans s0_lt_ell⟩).differentiableAt.differentiableWithinAt
  have hbound : ∀ s ∈ interior (Icc 0 s0), deriv rDeriv s ≤ 1 / ell := by
    intro s hs
    have hsi : s ∈ Ioo 0 s0 := by simpa only [interior_Icc] using hs
    rw [(zE ⟨hsi.1, hsi.2.trans s0_lt_ell⟩).deriv]
    exact rSecondDeriv_le_inv_ell hsi.1.le hsi.2.le
  exact (convex_Icc (0 : ℝ) s0).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hbound x hx y hy hxy

theorem rDeriv_lipschitz_of_continuous_monotone
    (hcont : ContinuousOn rDeriv (Icc 0 s0))
    (hmono : MonotoneOn rDeriv (Icc 0 s0))
    {x y : ℝ} (hx : x ∈ Icc 0 s0) (hy : y ∈ Icc 0 s0) :
    |rDeriv x - rDeriv y| ≤ (1 / ell) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · calc
      |rDeriv x - rDeriv y| = rDeriv y - rDeriv x := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hmono hx hy hxy))]
        ring
      _ ≤ (1 / ell) * (y - x) := rDeriv_increment_le_of_continuous hcont hx hy hxy
      _ = (1 / ell) * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact rDeriv_increment_le_of_continuous hcont hy hx hyx

theorem K_le_rGap_of_convex (hconvex : ConvexOn ℝ (Ico 0 ell) rGap)
    {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) : K s ≤ rGap s := by
  by_cases hsc : s ≤ s0
  · rw [K_eq_rGap_nonneg hs hsc]
  · have hsc' : s0 < s := lt_of_not_ge hsc
    rw [K_eq_tangent (s0_pos.trans hsc') hsc'.le]
    have hslope := hconvex.le_slope_of_hasDerivAt ⟨s0_pos.le, s0_lt_ell⟩
      ⟨hs, hsell⟩ hsc' (hasDerivAt_rGap ⟨s0_pos, s0_lt_ell⟩)
    rw [slope_def_field] at hslope
    have hmul := (le_div_iff₀ (sub_pos.mpr hsc')).mp hslope
    linarith

theorem K_nonneg_of_rGap_nonneg
    (hgap : ∀ s : ℝ, 0 ≤ s → s < ell → 0 ≤ rGap s)
    (hslope : 0 ≤ rDeriv s0 - 2) (s : ℝ) : 0 ≤ K s := by
  by_cases hs : s ≤ 0
  · rw [K_eq_zero_of_nonpos hs]
  · have hs' : 0 < s := lt_of_not_ge hs
    by_cases hsc : s ≤ s0
    · rw [K_eq_rGap hs' hsc]
      exact hgap s hs'.le (hsc.trans_lt s0_lt_ell)
    · have hsc' : s0 < s := lt_of_not_ge hsc
      rw [K_eq_tangent hs' hsc'.le]
      exact add_nonneg (hgap s0 s0_pos.le s0_lt_ell)
        (mul_nonneg hslope (sub_nonneg.mpr hsc'.le))

theorem convexOn_K_of_shape
    (hzero : HasDerivWithinAt rGap 0 (Ici 0) 0)
    (hmono : MonotoneOn rDeriv (Ico 0 ell)) : ConvexOn ℝ (Ici 0) K := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt K (KDeriv s) s := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl | hs
    · simpa only [KDeriv_zero] using zh hzero
    · exact hasDerivAt_K_pos hs
  have hc : ContinuousOn K (Ici 0) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ K (interior (Ici 0)) := by
    intro s hs
    exact (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (deriv K) (interior (Ici 0)) := by
    intro x hx y hy hxy
    rw [(hd x (interior_subset hx)).deriv, (hd y (interior_subset hy)).deriv]
    exact KDeriv_monotone_of_rDeriv hmono hxy
  exact hm.convexOn_of_deriv (convex_Ici 0) hc hdiff

theorem hasDerivAt_K {s : ℝ} (hs : 0 ≤ s) : HasDerivAt K (KDeriv s) s := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa only [KDeriv_zero] using
      zh hasDerivWithinAt_rGap_zero
  · exact hasDerivAt_K_pos hs

theorem continuousOn_K : ContinuousOn K (Ici 0) :=
  fun _s hs => (hasDerivAt_K hs).continuousAt.continuousWithinAt

theorem convexOn_K : ConvexOn ℝ (Ici 0) K :=
  convexOn_K_of_shape hasDerivWithinAt_rGap_zero monotoneOn_rDeriv

theorem K_nonneg (s : ℝ) : 0 ≤ K s :=
  K_nonneg_of_rGap_nonneg (fun _ hs hsell => rGap_nonneg hs hsell)
    (sub_nonneg.mpr (rDeriv_ge_two s0_pos.le s0_lt_ell)) s

theorem K_le_rGap {s : ℝ} (hs : 0 ≤ s) (hsell : s < ell) : K s ≤ rGap s :=
  K_le_rGap_of_convex convexOn_rGap hs hsell

theorem KDeriv_lipschitz (x y : ℝ) :
    |KDeriv x - KDeriv y| ≤ (1 / ell) * |x - y| := by
  apply KDeriv_lipschitz_of_rDeriv (le_of_lt (one_div_pos.mpr ell_pos))
  intro a ha b hb
  have hsub : Icc (0 : ℝ) s0 ⊆ Ico 0 ell :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt s0_lt_ell⟩
  exact rDeriv_lipschitz_of_continuous_monotone
    (continuousOn_rDeriv.mono hsub) (monotoneOn_rDeriv.mono hsub) ha hb

end LeanBlast.CourtadeKumar

end OAI

end

-- OAI.InformationTheory.BooleanNoise.PairEntropy
section

namespace OAI

noncomputable section

namespace LeanBlast.CourtadeKumar

theorem pair_mean_mem_Ioo (a b : ℝ) (h : |a| + |b| < 1) : a ∈ Set.Ioo (-1) 1 := by
  have ha : |a| < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg b)) h
  exact abs_lt.mp ha

theorem pair_add_mem_Ioo (a b : ℝ) (h : |a| + |b| < 1) : a + b ∈ Set.Ioo (-1) 1 := by
  exact abs_lt.mp (lt_of_le_of_lt (abs_add_le a b) h)

theorem pair_sub_mem_Ioo (a b : ℝ) (h : |a| + |b| < 1) : a - b ∈ Set.Ioo (-1) 1 := by
  exact abs_lt.mp (lt_of_le_of_lt (abs_sub a b) h)

theorem qN                 (a b : ℝ) (h : |a| + |b| < 1) : 0 < 1 + a := by
  have ha := (pair_mean_mem_Ioo a b h).1
  linarith

theorem qM                 (a b : ℝ) (h : |a| + |b| < 1) : 0 < 1 - a := by
  have ha := (pair_mean_mem_Ioo a b h).2
  linarith

theorem zH                    (a b : ℝ) (h : |a| + |b| < 1) : |b| < 1 + a := by
  linarith [neg_le_abs a]

theorem zG                    (a b : ℝ) (h : |a| + |b| < 1) : |b| < 1 - a := by
  linarith [le_abs_self a]

private theorem div_mem_Ioo (s b : ℝ) (hs : 0 < s) (hb : |b| < s) :
    b / s ∈ Set.Ioo (-1) 1 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hb
  constructor
  · apply (lt_div_iff₀ hs).2
    linarith
  · apply (div_lt_iff₀ hs).2
    linarith

theorem qz (a b : ℝ) (h : |a| + |b| < 1) :
    b / (1 + a) ∈ Set.Ioo (-1) 1 :=
  div_mem_Ioo (1 + a) b (qN a b h) (zH a b h)

theorem qy (a b : ℝ) (h : |a| + |b| < 1) :
    b / (1 - a) ∈ Set.Ioo (-1) 1 :=
  div_mem_Ioo (1 - a) b (qM a b h) (zG a b h)

theorem pair_variance_pos (a b : ℝ) (h : |a| + |b| < 1) : 0 < 1 - a ^ 2 := by
  have hp := mul_pos (qN a b h) (qM a b h)
  nlinarith

theorem pair_abs_lt_variance (a b : ℝ) (h : |a| + |b| < 1) :
    |b| < 1 - a ^ 2 := by
  have ha1 : |a| < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg b)) h
  have hprod := mul_nonneg (abs_nonneg a) (show 0 ≤ 1 - |a| by linarith)
  nlinarith [sq_abs a]

theorem pair_weighted_sq (a b : ℝ) (h : |a| + |b| < 1) :
    (1 + a) / 2 * (b / (1 + a)) ^ 2 + (1 - a) / 2 * (b / (1 - a)) ^ 2 =
      b ^ 2 / (1 - a ^ 2) := by
  have hp := ne_of_gt (qN a b h)
  have hm := ne_of_gt (qM a b h)
  have hv := ne_of_gt (pair_variance_pos a b h)
  field_simp
  ring

@[simp] theorem pairEntropyGap_zero (a : ℝ) : qC             a 0 = 0 := by
  simp [qC]

@[simp] theorem pairDissipation_zero (a : ℝ) : qL              a 0 = 0 := by
  simp [qL]

private theorem weighted_psi_div (s b : ℝ) (hs : 0 < s) (hb : |b| < s) :
    s / 2 * psi (b / s) =
      (s + b) / 4 * Real.log (s + b) + (s - b) / 4 * Real.log (s - b) -
        s / 2 * Real.log s := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hb
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hp : s + b ≠ 0 := ne_of_gt (by linarith)
  have hm : s - b ≠ 0 := ne_of_gt (by linarith)
  have hplus : 1 + b / s = (s + b) / s := by field_simp
  have hminus : 1 - b / s = (s - b) / s := by field_simp
  rw [psi, hplus, hminus, Real.log_div hp hs0, Real.log_div hm hs0]
  field_simp
  ring

theorem qg (a b : ℝ) (h : |a| + |b| < 1) :
    qC a b =
      (1 + a) / 2 * psi (b / (1 + a)) + (1 - a) / 2 * psi (b / (1 - a)) := by
  rw [weighted_psi_div (1 + a) b (qN a b h) (zH a b h),
    weighted_psi_div (1 - a) b (qM a b h) (zG a b h)]
  unfold qC entropy psi
  ring_nf

private theorem pair_artanh_eq_log_sub (x : ℝ) (hx : x ∈ Set.Ioo (-1) 1) :
    Real.artanh x = (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  rw [Real.artanh_eq_half_log ⟨le_of_lt hx.1, le_of_lt hx.2⟩,
    Real.log_div (ne_of_gt (by linarith [hx.1])) (ne_of_gt (by linarith [hx.2]))]
  ring

private theorem artanh_div (s b : ℝ) (hs : 0 < s) (hb : |b| < s) :
    Real.artanh (b / s) = (Real.log (s + b) - Real.log (s - b)) / 2 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hb
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hp : s + b ≠ 0 := ne_of_gt (by linarith)
  have hm : s - b ≠ 0 := ne_of_gt (by linarith)
  have hplus : 1 + b / s = (s + b) / s := by field_simp
  have hminus : 1 - b / s = (s - b) / s := by field_simp
  rw [pair_artanh_eq_log_sub _ (div_mem_Ioo s b hs hb), hplus, hminus,
    Real.log_div hp hs0, Real.log_div hm hs0]
  ring

theorem pairDissipation_weighted (a b : ℝ) (h : |a| + |b| < 1) :
    qL a b =
      (1 + a) / 2 * (b / (1 + a) * Real.artanh (b / (1 + a))) +
        (1 - a) / 2 * (b / (1 - a) * Real.artanh (b / (1 - a))) := by
  have hp : 1 + a ≠ 0 := ne_of_gt (qN a b h)
  have hm : 1 - a ≠ 0 := ne_of_gt (qM a b h)
  rw [qL, pair_artanh_eq_log_sub _ (pair_add_mem_Ioo a b h),
    pair_artanh_eq_log_sub _ (pair_sub_mem_Ioo a b h),
    artanh_div (1 + a) b (qN a b h) (zH a b h),
    artanh_div (1 - a) b (qM a b h) (zG a b h)]
  field_simp
  ring_nf

theorem pairDissipation_nonneg (a b : ℝ) (h : |a| + |b| < 1) :
    0 ≤ qL              a b := by
  unfold qL
  by_cases hb : 0 ≤ b
  · apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    exact Real.artanh_le_artanh (pair_sub_mem_Ioo a b h).1
      (pair_add_mem_Ioo a b h).2 (by linarith)
  · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    apply sub_nonpos.mpr
    exact Real.artanh_le_artanh (pair_add_mem_Ioo a b h).1
      (pair_sub_mem_Ioo a b h).2 (by linarith)

theorem pairEntropyGap_nonneg (a b : ℝ) (h : |a| + |b| < 1) :
    0 ≤ qC             a b := by
  rw [qg a b h]
  exact add_nonneg
    (mul_nonneg (by linarith [qN a b h]) (psi_nonneg _))
    (mul_nonneg (by linarith [qM a b h]) (psi_nonneg _))

theorem pairEntropyGap_div_variance_nonneg (a b : ℝ) (h : |a| + |b| < 1) :
    0 ≤ qC a b / (1 - a ^ 2) :=
  div_nonneg (pairEntropyGap_nonneg a b h) (le_of_lt (pair_variance_pos a b h))

theorem pairEntropyGap_lt_ell (a b : ℝ) (h : |a| + |b| < 1) :
    qC             a b < ell := by
  rw [qg a b h]
  calc
    _ < (1 + a) / 2 * ell + (1 - a) / 2 * ell :=
      add_lt_add
        (mul_lt_mul_of_pos_left (psi_lt_ell (qz a b h))
          (by linarith [qN a b h]))
        (mul_lt_mul_of_pos_left (psi_lt_ell (qy a b h))
          (by linarith [qM a b h]))
    _ = ell := by ring

theorem pairEntropyGap_le_quadratic (a b : ℝ) (h : |a| + |b| < 1) :
    qC             a b ≤ ell * (b ^ 2 / (1 - a ^ 2)) := by
  calc
    _ = (1 + a) / 2 * psi (b / (1 + a)) +
        (1 - a) / 2 * psi (b / (1 - a)) := qg a b h
    _ ≤ (1 + a) / 2 * (ell * (b / (1 + a)) ^ 2) +
        (1 - a) / 2 * (ell * (b / (1 - a)) ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (psi_le_ell_mul_sq (le_of_lt (abs_lt.mpr (qz a b h))))
          (by linarith [qN a b h]))
        (mul_le_mul_of_nonneg_left
          (psi_le_ell_mul_sq (le_of_lt (abs_lt.mpr (qy a b h))))
          (by linarith [qM a b h]))
    _ = ell * ((1 + a) / 2 * (b / (1 + a)) ^ 2 +
        (1 - a) / 2 * (b / (1 - a)) ^ 2) := by ring
    _ = _ := by rw [pair_weighted_sq a b h]

theorem pairEntropyGap_div_variance_lt_ell (a b : ℝ) (h : |a| + |b| < 1) :
    qC             a b / (1 - a ^ 2) < ell := by
  have hA := pair_variance_pos a b h
  have hb := pair_abs_lt_variance a b h
  have hprod := mul_pos (show 0 < 1 - a ^ 2 - |b| by linarith)
    (show 0 < 1 - a ^ 2 + |b| by linarith [abs_nonneg b])
  have hsq : b ^ 2 < (1 - a ^ 2) * (1 - a ^ 2) := by nlinarith [sq_abs b]
  have hratio : b ^ 2 / (1 - a ^ 2) < 1 - a ^ 2 := (div_lt_iff₀ hA).2 hsq
  apply (div_lt_iff₀ hA).2
  exact (pairEntropyGap_le_quadratic a b h).trans_lt
    (mul_lt_mul_of_pos_left hratio ell_pos)

theorem pairDissipation_weighted_r (a b : ℝ) (h : |a| + |b| < 1) :
    qL a b =
      (1 + a) / 2 * r (psi (b / (1 + a))) +
        (1 - a) / 2 * r (psi (b / (1 - a))) := by
  rw [r_psi (qz a b h), r_psi (qy a b h)]
  exact pairDissipation_weighted a b h

theorem r_pairEntropyGap_le_pairDissipation (a b : ℝ) (h : |a| + |b| < 1) :
    r (qC             a b) ≤ qL              a b := by
  have hp := qz a b h
  have hm := qy a b h
  have hJ := convexOn_r.2
    (show psi (b / (1 + a)) ∈ Set.Ico 0 ell from ⟨psi_nonneg _, psi_lt_ell hp⟩)
    (show psi (b / (1 - a)) ∈ Set.Ico 0 ell from ⟨psi_nonneg _, psi_lt_ell hm⟩)
    (show 0 ≤ (1 + a) / 2 by linarith [qN a b h])
    (show 0 ≤ (1 - a) / 2 by linarith [qM a b h])
    (show (1 + a) / 2 + (1 - a) / 2 = 1 by ring)
  simp only [smul_eq_mul] at hJ
  rw [← qg a b h] at hJ
  exact hJ.trans_eq (pairDissipation_weighted_r a b h).symm

theorem rGap_pairEntropyGap_le (a b : ℝ) (h : |a| + |b| < 1) :
    rGap (qC             a b) ≤ qL              a b - 2 * qC             a b := by
  exact sub_le_sub_right (r_pairEntropyGap_le_pairDissipation a b h) _

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.LambdaScalars
section

namespace OAI

noncomputable section

open scoped BigOperators Topology
open Set Filter

namespace LeanBlast.CourtadeKumar

def lambda (z : ℝ) : ℝ := if z = 0 then 1 else -Real.log (1 - z) / z

@[simp] theorem lambda_zero : lambda 0 = 1 := by simp [lambda]

theorem lambda_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    lambda z = -Real.log (1 - z) / z := by simp [lambda, hz]

theorem mul_lambda (z : ℝ) : z * lambda z = -Real.log (1 - z) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [lambda_of_ne_zero hz]
    field_simp

theorem hasSum_lambda {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun j : ℕ => z ^ j / ((j : ℝ) + 1)) (lambda z) := by
  by_cases hz : z = 0
  · subst z
    rw [lambda_zero]
    convert! (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) using 1
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  · have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |z| < 1 by rwa [abs_of_nonneg hz0])).div_const z
    rw [lambda_of_ne_zero hz]
    convert! hlog using 1
    ext j
    rw [pow_succ]
    field_simp

theorem monotoneOn_lambda : MonotoneOn lambda (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  apply hasSum_le _ (hasSum_lambda hx.1 hx.2) (hasSum_lambda hy.1 hy.2)
  intro j
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy j) (by positivity)

theorem one_le_lambda {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : 1 ≤ lambda z := by
  simpa using monotoneOn_lambda (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hz0, hz1⟩ hz0

theorem lambda_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : 0 ≤ lambda z :=
  zero_le_one.trans (one_le_lambda hz0 hz1)

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.JensenGaps
section

namespace OAI

noncomputable section

open scoped BigOperators

universe u

namespace LeanBlast.CourtadeKumar

theorem pow_tangent_remainder_nonneg (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x ^ (n + 1) - y ^ (n + 1) - (n + 1 : ℝ) * y ^ n * (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := add_nonneg (mul_nonneg hx ih)
      (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) (pow_nonneg hy n))
        (sq_nonneg (x - y)))
    convert! hp using 1
    push_cast
    simp only [pow_succ]
    ring

theorem pow_tangent_remainder_lower (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n + 1 : ℝ) * y ^ n * (x - y) ^ 2 ≤
      x ^ (n + 2) - y ^ (n + 2) - (n + 2 : ℝ) * y ^ (n + 1) * (x - y) := by
  have hp := mul_nonneg hx (pow_tangent_remainder_nonneg n x y hx hy)
  have hid : x ^ (n + 2) - y ^ (n + 2) - (n + 2 : ℝ) * y ^ (n + 1) * (x - y) =
      x * (x ^ (n + 1) - y ^ (n + 1) - (n + 1 : ℝ) * y ^ n * (x - y)) +
        (n + 1 : ℝ) * y ^ n * (x - y) ^ 2 := by
    simp only [pow_succ]
    ring
  rw [hid]
  linarith

section Weighted

variable {ι : Type u} [Fintype ι]

private abbrev qe (j : ℕ) : ℝ := ql j

theorem weighted_even_pow_jensen (w x : ι → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) :
    (∑ i, w i * x i) ^ (2 * n) ≤ ∑ i, w i * (x i) ^ (2 * n) := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ (2 * n)) :=
    (even_two_mul n).convexOn_pow
  simpa only [smul_eq_mul] using hc.map_sum_le (fun i _ => hw i) hprob
    (fun i _ => Set.mem_univ (x i))

theorem weighted_centered_second_moment (w x : ι → ℝ) (y : ℝ)
    (hprob : ∑ i, w i = 1) (hmean : ∑ i, w i * x i = y) :
    (∑ i, w i * (x i - y) ^ 2) = (∑ i, w i * (x i) ^ 2) - y ^ 2 := by
  calc
    (∑ i, w i * (x i - y) ^ 2) =
        ∑ i, (w i * (x i) ^ 2 - 2 * y * (w i * x i) + y ^ 2 * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, w i * (x i) ^ 2) - 2 * y * (∑ i, w i * x i) + y ^ 2 * (∑ i, w i) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hprob, hmean]; ring

theorem weighted_pow_gap_lower (w x : ι → ℝ) (y : ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) (hmean : ∑ i, w i * x i = y) :
    (n + 1 : ℝ) * y ^ n * ((∑ i, w i * (x i) ^ 2) - y ^ 2) ≤
      (∑ i, w i * (x i) ^ (n + 2)) - y ^ (n + 2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (pow_tangent_remainder_lower n (x i) y (hx i) hy) (hw i))
  have hleft : (∑ i, w i * ((n + 1 : ℝ) * y ^ n * (x i - y) ^ 2)) =
      (n + 1 : ℝ) * y ^ n * ((∑ i, w i * (x i) ^ 2) - y ^ 2) := by
    rw [← weighted_centered_second_moment w x y hprob hmean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i, w i *
      ((x i) ^ (n + 2) - y ^ (n + 2) - (n + 2 : ℝ) * y ^ (n + 1) * (x i - y))) =
      (∑ i, w i * (x i) ^ (n + 2)) - y ^ (n + 2) := by
    calc
      _ = ∑ i, (w i * (x i) ^ (n + 2) - y ^ (n + 2) * w i -
          (n + 2 : ℝ) * y ^ (n + 1) * (w i * x i - y * w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w i * (x i) ^ (n + 2)) - y ^ (n + 2) * (∑ i, w i) -
          (n + 2 : ℝ) * y ^ (n + 1) * ((∑ i, w i * x i) - y * (∑ i, w i)) := by
        simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      _ = _ := by rw [hprob, hmean]; ring
  rwa [hleft, hright] at h

theorem weighted_series_gap_hasSum (c : ℕ → ℝ) (p : ℕ → ℕ) (F : ℝ → ℝ)
    (w x : ι → ℝ) (y : ℝ)
    (hx : ∀ i, HasSum (fun j => c j * (x i) ^ (p j)) (F (x i)))
    (hy : HasSum (fun j => c j * y ^ (p j)) (F y)) :
    HasSum (fun j => 2 * c j * ((∑ i, w i * (x i) ^ (p j)) - y ^ (p j)))
      (2 * ((∑ i, w i * F (x i)) - F y)) := by
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => (hx i).mul_left (w i))
  have h := (hsum.sub hy).mul_left 2
  have heq : ∀ j, (∑ i, w i * (c j * (x i) ^ (p j))) =
      c j * (∑ i, w i * (x i) ^ (p j)) := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [heq] at h
  convert! h using 1
  ext j
  ring

private theorem entropy_series_gap_lower (F : ℝ → ℝ) (w x : ι → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hmean : ∑ i, w i * x i = y)
    (hx : ∀ i, HasSum (fun j => qe j * (x i) ^ (2 * (j + 1))) (F (x i)))
    (hy : HasSum (fun j => qe j * y ^ (2 * (j + 1))) (F y)) :
    (∑ i, w i * (x i) ^ 2) - y ^ 2 ≤ 2 * ((∑ i, w i * F (x i)) - F y) := by
  have hsum := weighted_series_gap_hasSum qe (fun j => 2 * (j + 1)) F w x y hx hy
  apply hasSum_le _ (hasSum_ite_eq (0 : ℕ) ((∑ i, w i * (x i) ^ 2) - y ^ 2)) hsum
  intro j
  by_cases hj : j = 0
  · subst j
    norm_num [qe]
  · simp only [if_neg hj]
    have hp := weighted_even_pow_jensen w x (j + 1) hw hprob
    rw [hmean] at hp
    exact mul_nonneg (mul_nonneg (by norm_num) (zL j)) (sub_nonneg.mpr hp)

private theorem entropy_series_gap_strengthened (F : ℝ → ℝ) (w x : ι → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hmean : ∑ i, w i * x i = y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hx : ∀ i, HasSum (fun j => qe j * (x i) ^ (2 * (j + 1))) (F (x i)))
    (hy : HasSum (fun j => qe j * y ^ (2 * (j + 1))) (F y)) :
    ((∑ i, w i * (x i) ^ 2) - y ^ 2) * lambda (y ^ 2) ≤
      2 * ((∑ i, w i * F (x i)) - F y) := by
  have hsum := weighted_series_gap_hasSum qe (fun j => 2 * (j + 1)) F w x y hx hy
  have hlambda := (hasSum_lambda (sq_nonneg y) (by nlinarith : y ^ 2 < 1)).mul_left
    ((∑ i, w i * (x i) ^ 2) - y ^ 2)
  apply hasSum_le _ hlambda hsum
  intro j
  have hp := weighted_pow_gap_lower w x y (2 * j) hw hprob hx0 hy0 hmean
  have hc : 0 ≤ 2 * qe                 j := mul_nonneg (by norm_num) (zL j)
  have h := mul_le_mul_of_nonneg_left hp hc
  have heq : 2 * qe j *
      ((2 * j + 1 : ℝ) * y ^ (2 * j) * ((∑ i, w i * (x i) ^ 2) - y ^ 2)) =
      ((∑ i, w i * (x i) ^ 2) - y ^ 2) * ((y ^ 2) ^ j / ((j : ℝ) + 1)) := by
    simp only [qe, ql, pow_mul]
    field_simp
  rw [show 2 * j + 2 = 2 * (j + 1) by omega] at h
  push_cast at h
  rwa [heq] at h

theorem weighted_psi_gap (w x : ι → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hmean : ∑ i, w i * x i = y)
    (hx : ∀ i, |x i| < 1) :
    (∑ i, w i * (x i) ^ 2) - y ^ 2 ≤ 2 * ((∑ i, w i * psi (x i)) - psi y) := by
  have hy : |y| < 1 := by
    apply abs_lt.mpr
    rw [← hmean]
    simpa only [smul_eq_mul, Set.mem_Ioo] using (convex_Ioo (-1 : ℝ) 1).sum_mem
      (fun i _ => hw i) hprob (fun i _ => abs_lt.mp (hx i))
  exact entropy_series_gap_lower psi w x y hw hprob hmean
    (fun i => hasSum_psi (hx i)) (hasSum_psi hy)

theorem weighted_psi_gap_strengthened (w x : ι → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hmean : ∑ i, w i * x i = y)
    (hx : ∀ i, |x i| < 1) (hx0 : ∀ i, 0 ≤ x i) :
    ((∑ i, w i * (x i) ^ 2) - y ^ 2) * lambda (y ^ 2) ≤
      2 * ((∑ i, w i * psi (x i)) - psi y) := by
  have hy : |y| < 1 := by
    apply abs_lt.mpr
    rw [← hmean]
    simpa only [smul_eq_mul, Set.mem_Ioo] using (convex_Ioo (-1 : ℝ) 1).sum_mem
      (fun i _ => hw i) hprob (fun i _ => abs_lt.mp (hx i))
  have hy0 : 0 ≤ y := by
    rw [← hmean]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx0 i))
  exact entropy_series_gap_strengthened psi w x y hw hprob hmean hx0 hy0
    (abs_lt.mp hy).2 (fun i => hasSum_psi (hx i)) (hasSum_psi hy)

private theorem normalized_ratio_weights_data (w t b : ι → ℝ) (T k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (hmass : ∑ i, w i * t i = T) (hmean : ∑ i, w i * b i = k) :
    (∀ i, 0 ≤ w i * t i / T) ∧ (∑ i, w i * t i / T) = 1 ∧
      (∑ i, (w i * t i / T) * (b i / t i)) = k / T := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hw i) (ht i).le) hT.le, ?_, ?_⟩
  · rw [← Finset.sum_div, hmass, div_self hT.ne']
  · calc
      _ = ∑ i, (w i * b i) / T := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(ht i).ne']
      _ = k / T := by rw [← Finset.sum_div, hmean]

private theorem rescale_perspective_gap (w t b : ι → ℝ) (T k C : ℝ)
    (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (hgap : ((∑ i, (w i * t i / T) * (b i / t i) ^ 2) - (k / T) ^ 2) * C ≤
      2 * ((∑ i, (w i * t i / T) * psi (b i / t i)) - psi (k / T))) :
    ((∑ i, w i * (b i) ^ 2 / t i) - k ^ 2 / T) * C ≤
      2 * ((∑ i, w i * t i * psi (b i / t i)) - T * psi (k / T)) := by
  have hsecond : (∑ i, (w i * t i / T) * (b i / t i) ^ 2) =
      (∑ i, w i * (b i) ^ 2 / t i) / T := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(ht i).ne']
  have hentropy : (∑ i, (w i * t i / T) * psi (b i / t i)) =
      (∑ i, w i * t i * psi (b i / t i)) / T := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsecond, hentropy] at hgap
  have h := mul_le_mul_of_nonneg_left hgap hT.le
  convert! h using 1 <;> field_simp

theorem weighted_perspective_gap (w t b : ι → ℝ) (T k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (hmass : ∑ i, w i * t i = T) (hmean : ∑ i, w i * b i = k)
    (hdom : ∀ i, |b i| < t i) :
    (∑ i, w i * (b i) ^ 2 / t i) - k ^ 2 / T ≤
      2 * ((∑ i, w i * t i * psi (b i / t i)) - T * psi (k / T)) := by
  obtain ⟨hq0, hq1, hqm⟩ := normalized_ratio_weights_data w t b T k hw ht hT hmass hmean
  have hx : ∀ i, |b i / t i| < 1 := by
    intro i
    rw [abs_div, abs_of_pos (ht i)]
    exact (div_lt_one (ht i)).mpr (hdom i)
  have hg := weighted_psi_gap (fun i => w i * t i / T) (fun i => b i / t i)
    (k / T) hq0 hq1 hqm hx
  simpa only [mul_one] using rescale_perspective_gap w t b T k 1 ht hT
    (by simpa only [mul_one] using hg)

theorem zg (w t b : ι → ℝ) (T k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (hmass : ∑ i, w i * t i = T) (hmean : ∑ i, w i * b i = k)
    (hdom : ∀ i, |b i| < t i) (hb : ∀ i, 0 ≤ b i) :
    ((∑ i, w i * (b i) ^ 2 / t i) - k ^ 2 / T) * lambda ((k / T) ^ 2) ≤
      2 * ((∑ i, w i * t i * psi (b i / t i)) - T * psi (k / T)) := by
  obtain ⟨hq0, hq1, hqm⟩ := normalized_ratio_weights_data w t b T k hw ht hT hmass hmean
  have hx : ∀ i, |b i / t i| < 1 := by
    intro i
    rw [abs_div, abs_of_pos (ht i)]
    exact (div_lt_one (ht i)).mpr (hdom i)
  have hg := weighted_psi_gap_strengthened (fun i => w i * t i / T) (fun i => b i / t i)
    (k / T) hq0 hq1 hqm hx (fun i => div_nonneg (hb i) (ht i).le)
  exact rescale_perspective_gap w t b T k (lambda ((k / T) ^ 2)) ht hT hg

theorem weighted_abs_mean_le (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i * x i| ≤ ∑ i, w i * |x i| := by
  calc
    |∑ i, w i * x i| ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, abs_of_nonneg (hw _)]

theorem weighted_pair_mean_interior (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hdom : ∀ i, |a i| + |b i| < 1) :
    |∑ i, w i * a i| + |∑ i, w i * b i| < 1 := by
  have havg : (∑ i, w i * (|a i| + |b i|)) < 1 := by
    simpa only [smul_eq_mul, Set.mem_Iio] using (convex_Iio (1 : ℝ)).sum_mem
      (fun i _ => hw i) hprob (fun i _ => hdom i)
  have h := add_le_add (weighted_abs_mean_le w a hw) (weighted_abs_mean_le w b hw)
  rw [← Finset.sum_add_distrib] at h
  simp only [← mul_add] at h
  exact h.trans_lt havg

theorem weighted_positive_mean (w t : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (ht : ∀ i, 0 < t i) :
    0 < ∑ i, w i * t i := by
  simpa only [smul_eq_mul, Set.mem_Ioi] using (convex_Ioi (0 : ℝ)).sum_mem
    (fun i _ => hw i) hprob (fun i _ => ht i)

theorem weighted_ratio_centered_identity (w t b : ι → ℝ) (y : ℝ)
    (ht : ∀ i, t i ≠ 0) :
    (∑ i, w i * t i * (b i / t i - y) ^ 2) =
      (∑ i, w i * (b i) ^ 2 / t i) - 2 * y * (∑ i, w i * b i) +
        y ^ 2 * (∑ i, w i * t i) := by
  calc
    _ = ∑ i, (w i * (b i) ^ 2 / t i - 2 * y * (w i * b i) +
        y ^ 2 * (w i * t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ht i]
      ring
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem weighted_ratio_variance_identity (w t b : ι → ℝ) (T k : ℝ)
    (ht : ∀ i, t i ≠ 0) (hT : T ≠ 0)
    (hmass : ∑ i, w i * t i = T) (hmean : ∑ i, w i * b i = k) :
    (∑ i, w i * t i * (b i / t i - k / T) ^ 2) =
      (∑ i, w i * (b i) ^ 2 / t i) - k ^ 2 / T := by
  rw [weighted_ratio_centered_identity w t b _ ht, hmass, hmean]
  field_simp
  ring

theorem zY (w t b : ι → ℝ) (T k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (hmass : ∑ i, w i * t i = T) (hmean : ∑ i, w i * b i = k) :
    0 ≤ (∑ i, w i * (b i) ^ 2 / t i) - k ^ 2 / T := by
  rw [← weighted_ratio_variance_identity w t b T k (fun i => (ht i).ne') hT.ne'
    hmass hmean]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw i) (ht i).le) (sq_nonneg _))

theorem weighted_variance_gap_lower_bound (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hdom : ∀ i, |a i| + |b i| < 1) :
    (∑ i, w i * b i) ^ 2 / (∑ i, w i * (1 - (a i) ^ 2)) -
        (∑ i, w i * b i) ^ 2 / (1 - (∑ i, w i * a i) ^ 2) ≤
      (∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) -
        (∑ i, w i * b i) ^ 2 / (1 - (∑ i, w i * a i) ^ 2) := by
  have ht : ∀ i, 0 < 1 - (a i) ^ 2 := by
    intro i
    have hi := hdom i
    have hsq := sq_abs (a i)
    nlinarith [abs_nonneg (a i), abs_nonneg (b i)]
  have hT := weighted_positive_mean w (fun i => 1 - (a i) ^ 2) hw hprob ht
  have h := zY w (fun i => 1 - (a i) ^ 2) b _ _
    hw ht hT rfl rfl
  linarith

theorem weighted_variance_gap_nonneg (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hdom : ∀ i, |a i| + |b i| < 1) :
    0 ≤ (∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) -
      (∑ i, w i * b i) ^ 2 / (1 - (∑ i, w i * a i) ^ 2) := by
  have ht : ∀ i, 0 < 1 - (a i) ^ 2 := by
    intro i
    have hi := hdom i
    nlinarith [sq_abs (a i), abs_nonneg (a i), abs_nonneg (b i)]
  have hT := weighted_positive_mean w (fun i => 1 - (a i) ^ 2) hw hprob ht
  have hj := weighted_even_pow_jensen w a 1 hw hprob
  norm_num only [Nat.mul_one] at hj
  have hW : (∑ i, w i * (1 - (a i) ^ 2)) ≤ 1 - (∑ i, w i * a i) ^ 2 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hprob]
    linarith
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (∑ i, w i * b i)) hT hW
  have h := weighted_variance_gap_lower_bound w a b hw hprob hdom
  linarith

private theorem pair_reciprocal_square_identity (a b : ℝ) (h : |a| + |b| < 1) :
    b ^ 2 / (1 + a) + b ^ 2 / (1 - a) = 2 * (b ^ 2 / (1 - a ^ 2)) := by
  have hp := (qN a b h).ne'
  have hm := (qM a b h).ne'
  have hv := (pair_variance_pos a b h).ne'
  field_simp
  ring

private theorem weighted_pair_gap_combine (w a b : ι → ℝ) (m k C : ℝ)
    (hdom : ∀ i, |a i| + |b i| < 1) (hcenter : |m| + |k| < 1)
    (hp : ((∑ i, w i * (b i) ^ 2 / (1 + a i)) - k ^ 2 / (1 + m)) * C ≤
      2 * ((∑ i, w i * (1 + a i) * psi (b i / (1 + a i))) -
        (1 + m) * psi (k / (1 + m))))
    (hm : ((∑ i, w i * (b i) ^ 2 / (1 - a i)) - k ^ 2 / (1 - m)) * C ≤
      2 * ((∑ i, w i * (1 - a i) * psi (b i / (1 - a i))) -
        (1 - m) * psi (k / (1 - m)))) :
    ((∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) - k ^ 2 / (1 - m ^ 2)) * C ≤
      2 * ((∑ i, w i * qC             (a i) (b i)) - qC             m k) := by
  have hv : (∑ i, w i * (b i) ^ 2 / (1 + a i)) +
      (∑ i, w i * (b i) ^ 2 / (1 - a i)) =
      2 * (∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = w i * ((b i) ^ 2 / (1 + a i) + (b i) ^ 2 / (1 - a i)) := by ring
      _ = _ := by rw [pair_reciprocal_square_identity (a i) (b i) (hdom i)]; ring
  have hvc := pair_reciprocal_square_identity m k hcenter
  have he : (∑ i, w i * (1 + a i) * psi (b i / (1 + a i))) +
      (∑ i, w i * (1 - a i) * psi (b i / (1 - a i))) =
      2 * (∑ i, w i * qC             (a i) (b i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [qg (a i) (b i) (hdom i)]
    ring
  have hec : (1 + m) * psi (k / (1 + m)) + (1 - m) * psi (k / (1 - m)) =
      2 * qC             m k := by
    rw [qg m k hcenter]
    ring
  have hvC := congrArg (fun z : ℝ => z * C) hv
  have hvcC := congrArg (fun z : ℝ => z * C) hvc
  nlinarith only [hp, hm, hvC, hvcC, he, hec]

theorem weighted_pair_jensen_gap (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hdom : ∀ i, |a i| + |b i| < 1) :
    (∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) -
      (∑ i, w i * b i) ^ 2 / (1 - (∑ i, w i * a i) ^ 2) ≤
      2 * ((∑ i, w i * qC (a i) (b i)) -
        qC             (∑ i, w i * a i) (∑ i, w i * b i)) := by
  let m := ∑ i, w i * a i
  let k := ∑ i, w i * b i
  have hc : |m| + |k| < 1 := weighted_pair_mean_interior w a b hw hprob hdom
  have hmp : (∑ i, w i * (1 + a i)) = 1 + m := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hprob, m]
  have hmm : (∑ i, w i * (1 - a i)) = 1 - m := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hprob, m]
  have hp := weighted_perspective_gap w (fun i => 1 + a i) b (1 + m) k hw
    (fun i => qN (a i) (b i) (hdom i))
    (qN m k hc) hmp rfl
    (fun i => zH (a i) (b i) (hdom i))
  have hm := weighted_perspective_gap w (fun i => 1 - a i) b (1 - m) k hw
    (fun i => qM (a i) (b i) (hdom i))
    (qM m k hc) hmm rfl
    (fun i => zG (a i) (b i) (hdom i))
  simpa only [mul_one] using weighted_pair_gap_combine w a b m k 1 hdom hc
    (by simpa only [mul_one] using hp) (by simpa only [mul_one] using hm)

private theorem lambda_ratio_min_le (m k t : ℝ) (hk : 0 ≤ k)
    (ht : 0 < t) (htmax : t ≤ 1 + |m|) (hkt : k < t) :
    lambda ((k / (1 + |m|)) ^ 2) ≤ lambda ((k / t) ^ 2) := by
  have hmax : 0 < 1 + |m| := by positivity
  have hx : 0 ≤ k / (1 + |m|) := div_nonneg hk hmax.le
  have hy : 0 ≤ k / t := div_nonneg hk ht.le
  have hxy := div_le_div_of_nonneg_left hk ht htmax
  have hy1 : k / t < 1 := (div_lt_one ht).mpr hkt
  apply monotoneOn_lambda
  · exact ⟨sq_nonneg _, by nlinarith⟩
  · exact ⟨sq_nonneg _, by nlinarith⟩
  · exact pow_le_pow_left₀ hx hxy 2

theorem weighted_pair_jensen_gap_strengthened (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hdom : ∀ i, |a i| + |b i| < 1) (hb : ∀ i, 0 ≤ b i) :
    ((∑ i, w i * (b i) ^ 2 / (1 - (a i) ^ 2)) -
      (∑ i, w i * b i) ^ 2 / (1 - (∑ i, w i * a i) ^ 2)) *
        lambda (((∑ i, w i * b i) / (1 + |∑ i, w i * a i|)) ^ 2) ≤
      2 * ((∑ i, w i * qC (a i) (b i)) -
        qC             (∑ i, w i * a i) (∑ i, w i * b i)) := by
  let m := ∑ i, w i * a i
  let k := ∑ i, w i * b i
  have hc : |m| + |k| < 1 := weighted_pair_mean_interior w a b hw hprob hdom
  have hk : 0 ≤ k := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hb i))
  have htp := qN m k hc
  have htm := qM m k hc
  have hp0 : ∀ i, 0 < 1 + a i := fun i => qN (a i) (b i) (hdom i)
  have hm0 : ∀ i, 0 < 1 - a i := fun i => qM (a i) (b i) (hdom i)
  have hmp : (∑ i, w i * (1 + a i)) = 1 + m := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hprob, m]
  have hmm : (∑ i, w i * (1 - a i)) = 1 - m := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hprob, m]
  have hp := zg w (fun i => 1 + a i) b (1 + m) k
    hw hp0 htp hmp rfl (fun i => zH (a i) (b i) (hdom i)) hb
  have hm := zg w (fun i => 1 - a i) b (1 - m) k
    hw hm0 htm hmm rfl (fun i => zG (a i) (b i) (hdom i)) hb
  have hvp := zY w (fun i => 1 + a i) b (1 + m) k
    hw hp0 htp hmp rfl
  have hvm := zY w (fun i => 1 - a i) b (1 - m) k
    hw hm0 htm hmm rfl
  have hcp := lambda_ratio_min_le m k (1 + m) hk htp (by linarith [le_abs_self m])
    (by simpa only [abs_of_nonneg hk] using zH m k hc)
  have hcm := lambda_ratio_min_le m k (1 - m) hk htm (by linarith [neg_le_abs m])
    (by simpa only [abs_of_nonneg hk] using zG m k hc)
  exact weighted_pair_gap_combine w a b m k _ hdom hc
    ((mul_le_mul_of_nonneg_left hcp hvp).trans hp)
    ((mul_le_mul_of_nonneg_left hcm hvm).trans hm)

end Weighted

private theorem qn (n : ℕ) :
    ∑ _ : Cube n, ((2 : ℝ) ^ n)⁻¹ = 1 := by
  simp [Cube, LeanBlast.GotsmanLinial.Cube]

private theorem qu {n : ℕ} (f : Cube n → ℝ) :
    cubeAverage f = ∑ x, ((2 : ℝ) ^ n)⁻¹ * f x := by
  rw [cubeAverage, ← Finset.mul_sum]
  ring

theorem convexOn_cubeAverage_le {n : ℕ} (F : ℝ → ℝ) {s : Set ℝ}
    (hF : ConvexOn ℝ s F) (v : Cube n → ℝ) (hv : ∀ x, v x ∈ s) :
    F (cubeAverage v) ≤ cubeAverage (fun x => F (v x)) := by
  simp only [qu]
  simpa only [smul_eq_mul] using hF.map_sum_le
    (fun (_ : Cube n) _ => inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
    (qn n) (fun x _ => hv x)

theorem pair_variance_gap_lower_bound {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    (cubeAverage b) ^ 2 / cubeAverage (fun x => 1 - (a x) ^ 2) -
        (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) ≤
      cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
        (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) := by
  simpa only [qu, ← mul_div_assoc] using
    weighted_variance_gap_lower_bound (fun _ => ((2 : ℝ) ^ n)⁻¹) a b
      (fun _ => by positivity) (qn n) hdom

theorem pair_variance_gap_nonneg {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    0 ≤ cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
      (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) := by
  simpa only [qu, ← mul_div_assoc] using
    weighted_variance_gap_nonneg (fun _ => ((2 : ℝ) ^ n)⁻¹) a b
      (fun _ => by positivity) (qn n) hdom

theorem pair_jensen_gap {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
      (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) ≤
      2 * (cubeAverage (fun x => qC (a x) (b x)) -
        qC             (cubeAverage a) (cubeAverage b)) := by
  simpa only [qu, ← mul_div_assoc] using
    weighted_pair_jensen_gap (fun _ => ((2 : ℝ) ^ n)⁻¹) a b
      (fun _ => by positivity) (qn n) hdom

theorem pair_jensen_gap_strengthened {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) (hb : ∀ x, 0 ≤ b x) :
    (cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
      (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2)) *
        lambda (((cubeAverage b) / (1 + |cubeAverage a|)) ^ 2) ≤
      2 * (cubeAverage (fun x => qC (a x) (b x)) -
        qC             (cubeAverage a) (cubeAverage b)) := by
  simpa only [qu, ← mul_div_assoc] using
    weighted_pair_jensen_gap_strengthened (fun _ => ((2 : ℝ) ^ n)⁻¹) a b
      (fun _ => by positivity) (qn n) hdom hb

theorem pair_jensen_gap_nonneg {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    qC (cubeAverage a) (cubeAverage b) ≤
      cubeAverage (fun x => qC             (a x) (b x)) := by
  have hv := pair_variance_gap_nonneg a b hdom
  have hj := pair_jensen_gap a b hdom
  linarith

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.CubeVariance
section

namespace OAI

open scoped BigOperators

noncomputable section

namespace LeanBlast.CourtadeKumar

variable {n : ℕ}

def qX (a m : ℝ) : ℝ :=
  (1 + a) / 2 * Real.log ((1 + a) / (1 + m)) +
    (1 - a) / 2 * Real.log ((1 - a) / (1 - m))

theorem one_sub_sq_pos_of_interior {a : ℝ} (ha : -1 < a ∧ a < 1) :
    0 < 1 - a ^ 2 := by
  nlinarith [mul_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 + a)]

theorem binaryRelativeEntropy_eq {a m : ℝ}
    (ha : -1 < a ∧ a < 1) (hm : -1 < m ∧ m < 1) :
    qX a m = psi a - psi m -
      (a - m) / 2 * (Real.log (1 + m) - Real.log (1 - m)) := by
  have hap : 1 + a ≠ 0 := ne_of_gt (by linarith)
  have ham : 1 - a ≠ 0 := ne_of_gt (by linarith)
  have hmp : 1 + m ≠ 0 := ne_of_gt (by linarith)
  have hmm : 1 - m ≠ 0 := ne_of_gt (by linarith)
  unfold qX psi
  rw [Real.log_div hap hmp, Real.log_div ham hmm]
  ring

theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos ha hb)) ha.le
  have heq : a * (1 - (a / b)⁻¹) = a - b := by
    field_simp
  rwa [heq] at h

theorem binaryRelativeEntropy_nonneg {a m : ℝ}
    (ha : -1 < a ∧ a < 1) (hm : -1 < m ∧ m < 1) :
    0 ≤ qX                    a m := by
  have hp := sub_le_mul_log_div (a := 1 + a) (b := 1 + m)
    (by linarith) (by linarith)
  have hm' := sub_le_mul_log_div (a := 1 - a) (b := 1 - m)
    (by linarith) (by linarith)
  unfold qX
  nlinarith

theorem binaryRelativeEntropy_le_sq_div {a m : ℝ}
    (ha : -1 < a ∧ a < 1) (hm : -1 < m ∧ m < 1) :
    qX                    a m ≤ (a - m) ^ 2 / (1 - m ^ 2) := by
  have hmp : 1 + m ≠ 0 := ne_of_gt (by linarith)
  have hmm : 1 - m ≠ 0 := ne_of_gt (by linarith)
  have hA : 1 - m ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_interior hm)
  have hp := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + m)))
    (show 0 ≤ (1 + a) / 2 by linarith)
  have hn := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - m)))
    (show 0 ≤ (1 - a) / 2 by linarith)
  calc
    qX a m ≤
        (1 + a) / 2 * ((1 + a) / (1 + m) - 1) +
          (1 - a) / 2 * ((1 - a) / (1 - m) - 1) := add_le_add hp hn
    _ = (a - m) ^ 2 / (1 - m ^ 2) := by
      field_simp
      ring

theorem informationDeficit_eq_average_psi (g : Cube n → ℝ) :
    qA                 g = cubeAverage (fun x => psi (g x)) - psi (cubeAverage g) := by
  unfold qA qD entropy
  rw [qp, cubeAverage_const]
  ring

theorem qv
    {g : Cube n → ℝ} (hg : qI g) :
    qA g =
      cubeAverage (fun x => qX                    (g x) (cubeAverage g)) := by
  let m := cubeAverage g
  let c := Real.log (1 + m) - Real.log (1 - m)
  have hlin : cubeAverage (fun x => (g x - m) / 2 * c) = 0 := by
    have heq : (fun x => (g x - m) / 2 * c) = (fun x => (c / 2) * (g x - m)) := by
      funext x
      ring
    rw [heq, cubeAverage_smul, qp, cubeAverage_const]
    dsimp [m]
    ring
  have heq : (fun x => qX (g x) m) =
      (fun x => psi (g x) - psi m - (g x - m) / 2 * c) := by
    funext x
    exact binaryRelativeEntropy_eq (hg x) hg.cubeAverage
  rw [show (fun x => qX (g x) (cubeAverage g)) =
      (fun x => qX (g x) m) from rfl, heq]
  rw [qp, qp, cubeAverage_const, hlin, sub_zero]
  exact informationDeficit_eq_average_psi g

theorem qj {g : Cube n → ℝ} (hg : qI g) :
    0 ≤ qA                 g := by
  rw [qv hg]
  exact cubeAverage_nonneg fun x => binaryRelativeEntropy_nonneg (hg x) hg.cubeAverage

theorem informationDeficit_le_variance_div {g : Cube n → ℝ} (hg : qI g) :
    qA                 g ≤ zN           g / qF           g := by
  rw [qv hg]
  calc
    cubeAverage (fun x => qX (g x) (cubeAverage g)) ≤
        cubeAverage (fun x => (g x - cubeAverage g) ^ 2 / (1 - (cubeAverage g) ^ 2)) :=
      cubeAverage_mono fun x => binaryRelativeEntropy_le_sq_div (hg x) hg.cubeAverage
    _ = zN g / qF g := cubeAverage_div _ _

theorem abs_cubeAverage_le (g : Cube n → ℝ) :
    |cubeAverage g| ≤ cubeAverage (fun x => |g x|) := by
  unfold cubeAverage
  rw [abs_div, abs_of_pos (qi n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (qi n).le

theorem cubeAverage_pairDomain {a b : Cube n → ℝ}
    (hdom : ∀ x, |a x| + |b x| < 1) :
    |cubeAverage a| + |cubeAverage b| < 1 := by
  calc
    |cubeAverage a| + |cubeAverage b| ≤
        cubeAverage (fun x => |a x|) + cubeAverage (fun x => |b x|) :=
      add_le_add (abs_cubeAverage_le a) (abs_cubeAverage_le b)
    _ = cubeAverage (fun x => |a x| + |b x|) := (zo _ _).symm
    _ < 1 := by simpa using ze hdom

theorem qI.of_pairDomain_left {a b : Cube n → ℝ}
    (hdom : ∀ x, |a x| + |b x| < 1) : qI         a := by
  intro x
  apply abs_lt.mp
  exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (hdom x)

theorem average_one_sub_sq_pos {g : Cube n → ℝ} (hg : qI g) :
    0 < cubeAverage (fun x => 1 - (g x) ^ 2) := by
  have h := ze (fun x => one_sub_sq_pos_of_interior (hg x))
  simpa using h

theorem scaled_informationDeficit_le_variance_gap (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    ((cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2)) * qA a ≤
      cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
        (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) := by
  have ha : qI a := qI.of_pairDomain_left hdom
  let A := 1 - (cubeAverage a) ^ 2
  let W := cubeAverage (fun x => 1 - (a x) ^ 2)
  let q := (cubeAverage b) ^ 2 / A
  have hA : 0 < A := one_sub_sq_pos_of_interior ha.cubeAverage
  have hW : 0 < W := average_one_sub_sq_pos ha
  have hvar : 0 ≤ zN a := cubeVariance_nonneg a
  have hWA : W = A - zN a := zF a
  have hWle : W ≤ A := by linarith
  have hq : 0 ≤ q := div_nonneg (sq_nonneg _) hA.le
  have hSa : qA a ≤ zN a / W :=
    (informationDeficit_le_variance_div ha).trans
      (div_le_div_of_nonneg_left hvar hW hWle)
  have halg : q * (zN a / W) = (cubeAverage b) ^ 2 / W -
      (cubeAverage b) ^ 2 / A := by
    have hv : zN           a = A - W := by linarith
    rw [hv]
    dsimp [q]
    field_simp
  calc
    q * qA a ≤ q * (zN a / W) :=
      mul_le_mul_of_nonneg_left hSa hq
    _ = (cubeAverage b) ^ 2 / W - (cubeAverage b) ^ 2 / A := halg
    _ ≤ _ := pair_variance_gap_lower_bound a b hdom

theorem entropy_product_le_scaled_informationDeficit (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    qC (cubeAverage a) (cubeAverage b) * qA a / ell ≤
      ((cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2)) * qA                 a := by
  have hSa : 0 ≤ qA a :=
    qj (qI.of_pairDomain_left hdom)
  have hJ := pairEntropyGap_le_quadratic (cubeAverage a) (cubeAverage b)
    (cubeAverage_pairDomain hdom)
  have hJdiv : qC (cubeAverage a) (cubeAverage b) / ell ≤
      (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) := by
    apply (div_le_iff₀ ell_pos).2
    exact hJ.trans_eq (mul_comm _ _)
  calc
    qC (cubeAverage a) (cubeAverage b) * qA a / ell =
        (qC             (cubeAverage a) (cubeAverage b) / ell) * qA                 a := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJdiv hSa

theorem entropy_product_le_variance_gap (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) :
    qC (cubeAverage a) (cubeAverage b) * qA a / ell ≤
      cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
        (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2) :=
  (entropy_product_le_scaled_informationDeficit a b hdom).trans
    (scaled_informationDeficit_le_variance_gap a b hdom)

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.PerspectiveJensen
section

namespace OAI

noncomputable section

open scoped BigOperators Topology
open Set Filter

universe u

namespace LeanBlast.CourtadeKumar

theorem weighted_perspective_jensen {ι : Type u} [Fintype ι]
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ioi 0) f)
    (p A H : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, 0 < A i)
    (hH : ∀ i, 0 < H i) (hS : 0 < ∑ i, p i * A i) :
    (∑ i, p i * A i) * f ((∑ i, p i * H i) / (∑ i, p i * A i)) ≤
      ∑ i, p i * A i * f (H i / A i) := by
  have hj := hf.map_centerMass_le
    (t := Finset.univ) (w := fun i => p i * A i) (p := fun i => H i / A i)
    (fun i _ => mul_nonneg (hp i) (hA i).le) hS (fun i _ => div_pos (hH i) (hA i))
  have heq : (∑ i, p i * A i * (H i / A i)) = ∑ i, p i * H i := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hA i).ne']
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at hj
  rw [heq] at hj
  have hm := mul_le_mul_of_nonneg_left hj hS.le
  simp only [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at hm
  simpa [← div_eq_inv_mul, mul_assoc] using hm

theorem cubeAverage_perspective_jensen {n : ℕ}
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ioi 0) f)
    (A H : Cube n → ℝ) (hA : ∀ i, 0 < A i) (hH : ∀ i, 0 < H i) :
    cubeAverage A * f (cubeAverage H / cubeAverage A) ≤
      cubeAverage (fun i => A i * f (H i / A i)) := by
  have hc : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hs : 0 < ∑ i, ((2 : ℝ) ^ n)⁻¹ * A i :=
    Finset.sum_pos (fun i _ => mul_pos (inv_pos.mpr hc) (hA i)) Finset.univ_nonempty
  have h := weighted_perspective_jensen f hf (fun _ => ((2 : ℝ) ^ n)⁻¹)
    A H (fun _ => (inv_pos.mpr hc).le) hA hH hs
  have havg (g : Cube n → ℝ) :
      (∑ i, ((2 : ℝ) ^ n)⁻¹ * g i) = cubeAverage g := by
    rw [← Finset.mul_sum, cubeAverage, div_eq_mul_inv]
    ring
  simpa only [mul_assoc, havg] using h

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.NormalizedPair
section

namespace OAI

open scoped BigOperators

namespace LeanBlast.CourtadeKumar

theorem hasSum_weighted_nonneg_of_single_crossing
    {x weight : ℕ → ℝ} {total : ℝ}
    (hs : HasSum x 0) (hws : HasSum (fun j => weight j * x j) total)
    (hw : Monotone weight)
    (hcross : ∀ i j, i ≤ j → 0 < x i → 0 ≤ x j) : 0 ≤ total := by
  classical
  by_cases hpos : ∃ j, 0 < x j
  · let k := Nat.find hpos
    have hk : 0 < x k := Nat.find_spec hpos
    have hbefore : ∀ j, j < k → x j ≤ 0 := by
      intro j hj
      exact le_of_not_gt (Nat.find_min hpos hj)
    have hafter : ∀ j, k ≤ j → 0 ≤ x j := fun j hj => hcross k j hj hk
    have hshift : HasSum (fun j => (weight j - weight k) * x j) total := by
      convert! hws.sub (hs.mul_left (weight k)) using 1
      · ext j
        ring
      · ring
    apply hshift.nonneg
    intro j
    by_cases hj : j < k
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw hj.le)) (hbefore j hj)
    · exact mul_nonneg (sub_nonneg.mpr (hw (le_of_not_gt hj)))
        (hafter j (le_of_not_gt hj))
  · have hx : ∀ j, x j ≤ 0 := fun j => le_of_not_gt (fun hj => hpos ⟨j, hj⟩)
    have hzero : ∀ j, x j = 0 := by
      intro j
      have hle : -x j ≤ (0 : ℝ) := by
        simpa using le_hasSum hs.neg j (fun i _ => neg_nonneg.mpr (hx i))
      linarith [hx j]
    exact hws.nonneg (fun j => by rw [hzero j]; simp)

theorem logconvex_single_crossing {z : ℕ → ℝ}
    (hz : ∀ j, 0 ≤ z j) (hz0 : z 0 ≤ 1)
    (hlog : ∀ j, z (j + 1) ^ 2 ≤ z j * z (j + 2))
    (i j : ℕ) (hij : i ≤ j) (hi : 1 < z i) : 1 < z j := by
  have hprevious : ∀ n, 1 < z (n + 1) → z n ≤ z (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      exact hz0.trans h.le
    | succ n ih =>
      intro h
      change 1 < z (n + 2) at h
      change z (n + 1) ≤ z (n + 2)
      by_contra hnot
      have hdesc : z (n + 2) < z (n + 1) := lt_of_not_ge hnot
      have hprev := ih (h.trans hdesc)
      have hmul := mul_le_mul_of_nonneg_right hprev (hz (n + 2))
      have hsq := hlog n
      nlinarith
  have hnext : ∀ n, 1 < z n → 1 < z (n + 1) := by
    intro n hn
    cases n with
    | zero => exact (not_lt_of_ge hz0 hn).elim
    | succ n =>
      have hprev := hprevious n hn
      have hmul := mul_le_mul_of_nonneg_right hprev (hz (n + 2))
      have hsq := hlog n
      change 1 < z (n + 2)
      nlinarith
  exact Nat.le_induction hi (fun n _ hn => hnext n hn) j hij

theorem logconvex_mul_pow {m : ℕ → ℝ}
    (hlog : ∀ j, m (j + 1) ^ 2 ≤ m j * m (j + 2)) (c : ℝ) (j : ℕ) :
    (m (j + 1) * c ^ (j + 1)) ^ 2 ≤
      (m j * c ^ j) * (m (j + 2) * c ^ (j + 2)) := by
  calc
    (m (j + 1) * c ^ (j + 1)) ^ 2 =
        m (j + 1) ^ 2 * (c ^ (j + 1)) ^ 2 := mul_pow _ _ _
    _ ≤ (m j * m (j + 2)) * (c ^ (j + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (hlog j) (sq_nonneg _)
    _ = (m j * c ^ j) * (m (j + 2) * c ^ (j + 2)) := by
      simp only [pow_add, pow_one, pow_two]
      ring

theorem logconvex_geometric_single_crossing {m : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hm0 : m 0 ≤ 1)
    (hlog : ∀ j, m (j + 1) ^ 2 ≤ m j * m (j + 2))
    {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) (hij : i ≤ j)
    (hi : t ^ i < m i) : t ^ j < m j := by
  by_cases ht0 : t = 0
  · subst t
    by_cases hi0 : i = 0
    · subst i
      simp only [pow_zero] at hi
      exact (not_lt_of_ge hm0 hi).elim
    · have hmi : 0 < m i := by simpa [zero_pow hi0] using hi
      have hpositive : ∀ n, 0 < m (n + 1) → 0 < m (n + 2) := by
        intro n hn
        have hsq := hlog n
        have hm0 := hm n
        have hm2 := hm (n + 2)
        nlinarith
      have htail : ∀ k, i ≤ k → 0 < m k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hmi
        | succ k hk ih =>
          obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact hpositive l ih
      have hj0 : j ≠ 0 := by omega
      simpa [zero_pow hj0] using htail j hij
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hzi : 1 < m i * (t⁻¹) ^ i := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (lt_div_iff₀ (pow_pos htpos i)).mpr (by simpa using hi)
    have hzj := logconvex_single_crossing
      (z := fun k => m k * (t⁻¹) ^ k)
      (fun k => mul_nonneg (hm k) (pow_nonneg (inv_nonneg.mpr ht) k))
      (by simpa using hm0) (logconvex_mul_pow hlog (t⁻¹)) i j hij hzi
    change 1 < m j * (t⁻¹) ^ j at hzj
    rw [inv_pow, ← div_eq_mul_inv] at hzj
    simpa only [one_mul] using (lt_div_iff₀ (pow_pos htpos j)).mp hzj

theorem weighted_hasSum_le_of_logconvex
    {m c weight : ℕ → ℝ} {t mass moment geometricMoment : ℝ}
    (hm : ∀ j, 0 ≤ m j) (hm0 : m 0 ≤ 1)
    (hlog : ∀ j, m (j + 1) ^ 2 ≤ m j * m (j + 2))
    (hc : ∀ j, 0 ≤ c j) (hw : Monotone weight) (ht : 0 ≤ t)
    (hs : HasSum (fun k => c k * m (k + 1)) mass)
    (hts : HasSum (fun k => c k * t ^ (k + 1)) mass)
    (hws : HasSum (fun k => weight k * (c k * m (k + 1))) moment)
    (hwts : HasSum (fun k => weight k * (c k * t ^ (k + 1))) geometricMoment) :
    geometricMoment ≤ moment := by
  have hdiff : HasSum (fun k => c k * (m (k + 1) - t ^ (k + 1))) 0 := by
    convert! hs.sub hts using 1
    · ext k
      ring
    · ring
  have hwdiff : HasSum
      (fun k => weight k * (c k * (m (k + 1) - t ^ (k + 1))))
      (moment - geometricMoment) := by
    convert! hws.sub hwts using 1
    ext k
    ring
  have hnonneg := hasSum_weighted_nonneg_of_single_crossing hdiff hwdiff hw ?_
  · linarith
  · intro i j hij hi
    have hmi : t ^ (i + 1) < m (i + 1) := by
      have hci := hc i
      nlinarith
    have hmj := logconvex_geometric_single_crossing hm hm0 hlog ht
      (i + 1) (j + 1) (Nat.add_le_add_right hij 1) hmi
    exact mul_nonneg (hc j) (sub_nonneg.mpr hmj.le)

noncomputable def rawPairMoment (a b : ℝ) (j : ℕ) : ℝ :=
  (1 + a) / 2 * (b / (1 + a)) ^ (2 * j) +
    (1 - a) / 2 * (b / (1 - a)) ^ (2 * j)

noncomputable def normalizedPairMoment (a b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else rawPairMoment a b j / (1 - a ^ 2)

@[simp]
theorem normalizedPairMoment_zero (a b : ℝ) : normalizedPairMoment a b 0 = 1 := by
  simp [normalizedPairMoment]

@[simp]
theorem normalizedPairMoment_succ (a b : ℝ) (j : ℕ) :
    normalizedPairMoment a b (j + 1) = rawPairMoment a b (j + 1) / (1 - a ^ 2) := by
  simp [normalizedPairMoment]

theorem zX                        {a b : ℝ} (hab : |a| + |b| < 1) : 0 < 1 - a ^ 2 := by
  have h := mul_pos (qN a b hab) (qM a b hab)
  nlinarith

theorem two_atom_moment_logconvex (w u p q : ℝ)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hp : 0 ≤ p) (hq : 0 ≤ q) (j : ℕ) :
    (w * p ^ (j + 1) + u * q ^ (j + 1)) ^ 2 ≤
      (w * p ^ j + u * q ^ j) * (w * p ^ (j + 2) + u * q ^ (j + 2)) := by
  have hnonneg : 0 ≤ w * u * p ^ j * q ^ j * (p - q) ^ 2 := by positivity
  have heq :
      (w * p ^ j + u * q ^ j) * (w * p ^ (j + 2) + u * q ^ (j + 2)) -
          (w * p ^ (j + 1) + u * q ^ (j + 1)) ^ 2 =
        w * u * p ^ j * q ^ j * (p - q) ^ 2 := by
    simp only [pow_add, pow_one, pow_two]
    ring
  linarith

theorem rawPairMoment_logconvex {a b : ℝ} (hab : |a| + |b| < 1) (j : ℕ) :
    rawPairMoment a b (j + 1) ^ 2 ≤
      rawPairMoment a b j * rawPairMoment a b (j + 2) := by
  simpa only [rawPairMoment, ← pow_mul] using
    two_atom_moment_logconvex ((1 + a) / 2) ((1 - a) / 2)
      ((b / (1 + a)) ^ 2) ((b / (1 - a)) ^ 2)
      (le_of_lt (div_pos (qN                 a b hab) (by norm_num)))
      (le_of_lt (div_pos (qM                 a b hab) (by norm_num)))
      (sq_nonneg _) (sq_nonneg _) j

theorem normalizedPairMoment_nonneg {a b : ℝ} (hab : |a| + |b| < 1) (j : ℕ) :
    0 ≤ normalizedPairMoment a b j := by
  unfold normalizedPairMoment
  split_ifs with hj
  · norm_num
  · apply div_nonneg _ (zX hab).le
    unfold rawPairMoment
    apply add_nonneg
    · apply mul_nonneg (by linarith [qN a b hab])
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) j
    · apply mul_nonneg (by linarith [qM a b hab])
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) j

theorem normalizedPairMoment_one {a b : ℝ} (hab : |a| + |b| < 1) :
    normalizedPairMoment a b 1 = b ^ 2 / (1 - a ^ 2) ^ 2 := by
  have hp := ne_of_gt (qN a b hab)
  have hm := ne_of_gt (qM a b hab)
  have hA := ne_of_gt (zX hab)
  norm_num [normalizedPairMoment, rawPairMoment]
  field_simp
  ring

theorem normalizedPairMoment_two {a b : ℝ} (hab : |a| + |b| < 1) :
    normalizedPairMoment a b 2 = b ^ 4 * (1 + 3 * a ^ 2) / (1 - a ^ 2) ^ 4 := by
  have hp := ne_of_gt (qN a b hab)
  have hm := ne_of_gt (qM a b hab)
  have hA := ne_of_gt (zX hab)
  norm_num [normalizedPairMoment, rawPairMoment]
  field_simp
  ring

theorem normalizedPairMoment_logconvex {a b : ℝ} (hab : |a| + |b| < 1) (j : ℕ) :
    normalizedPairMoment a b (j + 1) ^ 2 ≤
      normalizedPairMoment a b j * normalizedPairMoment a b (j + 2) := by
  cases j with
  | zero =>
    rw [normalizedPairMoment_zero, one_mul, normalizedPairMoment_one hab,
      normalizedPairMoment_two hab]
    calc
      (b ^ 2 / (1 - a ^ 2) ^ 2) ^ 2 = b ^ 4 / (1 - a ^ 2) ^ 4 := by
        rw [div_pow, ← pow_mul, ← pow_mul]
      _ ≤ b ^ 4 * (1 + 3 * a ^ 2) / (1 - a ^ 2) ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [show 0 ≤ 3 * a ^ 2 * b ^ 4 by positivity]
  | succ j =>
    change (rawPairMoment a b (j + 2) / (1 - a ^ 2)) ^ 2 ≤
      (rawPairMoment a b (j + 1) / (1 - a ^ 2)) *
        (rawPairMoment a b (j + 3) / (1 - a ^ 2))
    rw [div_pow, div_mul_div_comm, ← pow_two (1 - a ^ 2)]
    exact div_le_div_of_nonneg_right (rawPairMoment_logconvex hab (j + 1))
      (sq_nonneg (1 - a ^ 2))

theorem hasSum_normalizedPairEntropy {a b : ℝ} (hab : |a| + |b| < 1) :
    HasSum (fun k => ql k * normalizedPairMoment a b (k + 1))
      (qC             a b / (1 - a ^ 2)) := by
  have hp := hasSum_psi (abs_lt.mpr (qz a b hab))
  have hm := hasSum_psi (abs_lt.mpr (qy a b hab))
  have hs := ((hp.mul_left ((1 + a) / 2)).add
    (hm.mul_left ((1 - a) / 2))).div_const (1 - a ^ 2)
  convert! hs using 1
  · ext k
    rw [normalizedPairMoment_succ]
    unfold rawPairMoment
    ring
  · rw [qg a b hab]

theorem hasSum_normalizedPairDissipation {a b : ℝ} (hab : |a| + |b| < 1) :
    HasSum (fun k : ℕ => (2 * ((k : ℝ) + 1)) *
      (ql k * normalizedPairMoment a b (k + 1)))
      (qL              a b / (1 - a ^ 2)) := by
  have hp := hasSum_mul_artanh (abs_lt.mpr (qz a b hab))
  have hm := hasSum_mul_artanh (abs_lt.mpr (qy a b hab))
  have hs := ((hp.mul_left ((1 + a) / 2)).add
    (hm.mul_left ((1 - a) / 2))).div_const (1 - a ^ 2)
  convert! hs using 1
  · ext k
    rw [normalizedPairMoment_succ]
    unfold rawPairMoment
    ring
  · rw [pairDissipation_weighted a b hab]

theorem normalized_pair_dissipation_ge_of_psi {a b v : ℝ}
    (hab : |a| + |b| < 1) (hv : |v| < 1)
    (hvpsi : psi v = qC a b / (1 - a ^ 2)) :
    v * Real.artanh v ≤ qL              a b / (1 - a ^ 2) := by
  apply weighted_hasSum_le_of_logconvex
    (m := normalizedPairMoment a b) (c := ql)
    (weight := fun k => 2 * ((k : ℝ) + 1)) (t := v ^ 2)
    (normalizedPairMoment_nonneg hab)
    (by simp) (normalizedPairMoment_logconvex hab) zL
  · intro i j hij
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    dsimp
    linarith
  · exact sq_nonneg v
  · exact hasSum_normalizedPairEntropy hab
  · simpa only [← pow_mul, hvpsi] using hasSum_psi hv
  · exact hasSum_normalizedPairDissipation hab
  · simpa only [← pow_mul, mul_assoc] using hasSum_mul_artanh hv

theorem normalized_pair_dissipation_ge_r {a b : ℝ} (hab : |a| + |b| < 1) :
    r (qC             a b / (1 - a ^ 2)) ≤ qL              a b / (1 - a ^ 2) := by
  have hs0 := pairEntropyGap_div_variance_nonneg a b hab
  have hs1 := pairEntropyGap_div_variance_lt_ell a b hab
  have hv := psiInv_mem_Ico hs0 hs1
  exact normalized_pair_dissipation_ge_of_psi hab
    (by simpa only [abs_of_nonneg hv.1] using hv.2) (psi_psiInv hs0 hs1)

private theorem normalized_pair_bound_of_antitone
    (hanti : AntitoneOn L (Set.Ioi 0)) {a b : ℝ} (hab : |a| + |b| < 1) :
    (1 - a ^ 2) *
        L (((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2)) ≤
      qL              a b - 2 * qC             a b := by
  have hA := zX hab
  have hs0 := pairEntropyGap_div_variance_nonneg a b hab
  have hs1 := pairEntropyGap_div_variance_lt_ell a b hab
  have hlow : 0 < ell - qC a b / (1 - a ^ 2) := sub_pos.mpr hs1
  have ha : |a| ≤ 1 :=
    (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg b)) hab).le
  have hH := ell_mul_one_sub_sq_le_entropy ha
  have hratio : ell - qC a b / (1 - a ^ 2) ≤
      ((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2) := by
    apply (le_div_iff₀ hA).mpr
    calc
      (ell - qC a b / (1 - a ^ 2)) * (1 - a ^ 2) =
          ell * (1 - a ^ 2) - qC             a b := by
        field_simp
      _ ≤ entropy a - qC a b := sub_le_sub_right hH _
      _ = (entropy (a + b) + entropy (a - b)) / 2 := by
        unfold qC
        ring
  have hL := hanti hlow (hlow.trans_le hratio) hratio
  rw [L_ell_sub hs0 hs1] at hL
  have hr := normalized_pair_dissipation_ge_r hab
  have hbound :
      L (((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2)) ≤
        (qL              a b - 2 * qC             a b) / (1 - a ^ 2) := by
    calc
      _ ≤ r (qC a b / (1 - a ^ 2)) -
          2 * (qC a b / (1 - a ^ 2)) := hL
      _ ≤ qL a b / (1 - a ^ 2) -
          2 * (qC a b / (1 - a ^ 2)) := sub_le_sub_right hr _
      _ = _ := by ring
  simpa only [mul_comm] using (le_div_iff₀ hA).mp hbound

theorem normalized_pair_bound {a b : ℝ} (hab : |a| + |b| < 1) :
    (1 - a ^ 2) *
        L (((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2)) ≤
      qL a b - 2 * qC a b :=
  normalized_pair_bound_of_antitone antitoneOn_L hab

end LeanBlast.CourtadeKumar

end OAI

end

-- OAI.InformationTheory.BooleanNoise.PerspectiveLogTrapezoid
section

namespace OAI

noncomputable section

namespace LeanBlast.CourtadeKumar

private def trapezoidGap (q w : ℝ) : ℝ :=
  (1 + w - 2 * q) * (Real.log (1 - q) - Real.log (w - q)) +
    (1 + w) * Real.log w

private def trapezoidGapDeriv (q w : ℝ) : ℝ :=
  Real.log (1 - q) - Real.log (w - q) - (1 + w - 2 * q) / (w - q) +
    Real.log w + (1 + w) / w

private theorem hasDerivAt_trapezoidGap (q w : ℝ) (hw0 : 0 < w) (hqw : q < w) :
    HasDerivAt (trapezoidGap q) (trapezoidGapDeriv q w) w := by
  have ha := ((hasDerivAt_id w).const_add (1 : ℝ)).sub_const (2 * q)
  have hb := HasDerivAt.const_sub (Real.log (1 - q))
    (((hasDerivAt_id w).sub_const q).log (ne_of_gt (sub_pos.mpr hqw)))
  have hc := ((hasDerivAt_id w).const_add (1 : ℝ)).mul
    (Real.hasDerivAt_log (ne_of_gt hw0))
  convert! (ha.mul hb).add hc using 1
  dsimp [trapezoidGap, trapezoidGapDeriv]
  ring

private theorem trapezoidGapDeriv_nonpos (q w : ℝ)
    (hq0 : 0 ≤ q) (hqw : q < w) (hw1 : w ≤ 1) : trapezoidGapDeriv q w ≤ 0 := by
  have hw0 : 0 < w := lt_of_le_of_lt hq0 hqw
  have hd : 0 < w - q := sub_pos.mpr hqw
  have hq1 : q < 1 := lt_of_lt_of_le hqw hw1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let r : ℝ := (1 - q) * w / (w - q)
  have hr : 0 < r := div_pos (mul_pos h1q hw0) hd
  have hlog := Real.log_le_sub_one_of_pos hr
  have hlogeq : Real.log r = Real.log (1 - q) + Real.log w - Real.log (w - q) := by
    dsimp [r]
    rw [Real.log_div (ne_of_gt (mul_pos h1q hw0)) (ne_of_gt hd),
      Real.log_mul (ne_of_gt h1q) (ne_of_gt hw0)]
  rw [hlogeq] at hlog
  have hrem : r - 1 + (1 + w) / w - (1 + w - 2 * q) / (w - q) =
      -q * (1 - w) ^ 2 / (w * (w - q)) := by
    dsimp [r]
    field_simp [ne_of_gt hw0, ne_of_gt hd]
    ring
  have hrest : r - 1 + (1 + w) / w - (1 + w - 2 * q) / (w - q) ≤ 0 := by
    rw [hrem]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq0) (sq_nonneg _))
      (mul_nonneg hw0.le hd.le)
  unfold trapezoidGapDeriv
  linarith

private theorem trapezoidGap_nonneg (q w : ℝ)
    (hq0 : 0 ≤ q) (hqw : q < w) (hw1 : w ≤ 1) : 0 ≤ trapezoidGap q w := by
  have hw0 : 0 < w := lt_of_le_of_lt hq0 hqw
  have hd (v : ℝ) (hv : v ∈ Set.Icc w 1) :
      HasDerivAt (trapezoidGap q) (trapezoidGapDeriv q v) v :=
    hasDerivAt_trapezoidGap q v (lt_of_lt_of_le hw0 hv.1) (lt_of_lt_of_le hqw hv.1)
  have hanti : AntitoneOn (trapezoidGap q) (Set.Icc w 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc w 1)
    · intro v hv
      exact (hd v hv).continuousAt.continuousWithinAt
    · intro v hv
      exact (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hvm : v ∈ Set.Icc w 1 := interior_subset hv
      rw [(hd v hvm).deriv]
      exact trapezoidGapDeriv_nonpos q v hq0 (lt_of_lt_of_le hqw hvm.1) hvm.2
  have h := hanti ⟨le_refl w, hw1⟩ ⟨hw1, le_refl 1⟩ hw1
  simpa [trapezoidGap] using h

theorem perspective_log_trapezoid (q w : ℝ)
    (hq0 : 0 ≤ q) (hqw : q < w) (hw1 : w ≤ 1) :
    2 * ((w - q) * Real.log (w - q) - (1 - q) * Real.log (1 - q) -
      w * Real.log w) ≤
      (1 - w) * (-Real.log (1 - q / w) - Real.log (1 - q)) := by
  have hw0 : 0 < w := lt_of_le_of_lt hq0 hqw
  have hd : 0 < w - q := sub_pos.mpr hqw
  have hlog : Real.log (1 - q / w) = Real.log (w - q) - Real.log w := by
    rw [show 1 - q / w = (w - q) / w by field_simp]
    exact Real.log_div (ne_of_gt hd) (ne_of_gt hw0)
  have hgap := trapezoidGap_nonneg q w hq0 hqw hw1
  rw [hlog]
  unfold trapezoidGap at hgap
  nlinarith only [hgap]

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.ConcavityAcrossJoin
section

namespace OAI

noncomputable section

open Set

namespace LeanBlast.CourtadeKumar

theorem antitoneOn_Ioi_of_hasDerivAt_nonpos_except
    (f f' : ℝ → ℝ) (a c : ℝ)
    (hf : ContinuousOn f (Ioi a))
    (hd : ∀ x, a < x → x ≠ c → HasDerivAt f (f' x) x)
    (hneg : ∀ x, a < x → x ≠ c → f' x ≤ 0) :
    AntitoneOn f (Ioi a) := by
  have hsegment (l r : ℝ) (hal : a < l) (hlr : l ≤ r)
      (hc : c ∉ Ioo l r) : f r ≤ f l := by
    have hanti : AntitoneOn f (Icc l r) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc l r)
      · exact hf.mono (fun _ hz => hal.trans_le hz.1)
      · intro z hz
        rw [interior_Icc] at hz
        have hzc : z ≠ c := by
          rintro rfl
          exact hc hz
        exact (hd z (hal.trans hz.1) hzc).hasDerivWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hzc : z ≠ c := by
          rintro rfl
          exact hc hz
        exact hneg z (hal.trans hz.1) hzc
    exact hanti ⟨le_rfl, hlr⟩ ⟨hlr, le_rfl⟩ hlr
  intro x hx y hy hxy
  by_cases hc : c ∈ Ioo x y
  · exact (hsegment c y (hx.trans hc.1) hc.2.le (by simp)).trans
      (hsegment x c hx hc.1.le (by simp))
  · exact hsegment x y hx hxy hc

theorem concaveOn_Ioi_of_hasDerivAt2_nonpos_except
    (f f' f'' : ℝ → ℝ) (a c : ℝ)
    (hd : ∀ x, a < x → HasDerivAt f (f' x) x)
    (hcf' : ContinuousOn f' (Ioi a))
    (hd' : ∀ x, a < x → x ≠ c → HasDerivAt f' (f'' x) x)
    (hneg : ∀ x, a < x → x ≠ c → f'' x ≤ 0) :
    ConcaveOn ℝ (Ioi a) f := by
  have hanti := antitoneOn_Ioi_of_hasDerivAt_nonpos_except f' f'' a c hcf' hd' hneg
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi a)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact hanti hx hy hxy

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.PerspectiveCalculus
section

namespace OAI

noncomputable section

open Set

namespace LeanBlast.CourtadeKumar

def logCorrectedPerspective (f : ℝ → ℝ) (x C v : ℝ) : ℝ :=
  v * f (x / v) - C * v * Real.log v

def qm (f f' : ℝ → ℝ) (x C v : ℝ) : ℝ :=
  f (x / v) - (x / v) * f' (x / v) - C * (Real.log v + 1)

def zP (f'' : ℝ → ℝ) (x C v : ℝ) : ℝ :=
  ((x / v) ^ 2 * f'' (x / v) - C) / v

private theorem hasDerivAt_const_quotient (x v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun w : ℝ => x / w) (-x / v ^ 2) v := by
  convert! (hasDerivAt_const v x).div (hasDerivAt_id v) (ne_of_gt hv) using 1
  simp

theorem hasDerivAt_logCorrectedPerspective (f f' : ℝ → ℝ) (x C : ℝ)
    {v : ℝ} (hv : 0 < v) (hf : HasDerivAt f (f' (x / v)) (x / v)) :
    HasDerivAt (logCorrectedPerspective f x C)
      (qm                           f f' x C v) v := by
  have hi := hasDerivAt_const_quotient x v hv
  have hp := (hasDerivAt_id v).mul (hf.comp v hi)
  have hl := ((hasDerivAt_id v).mul (Real.hasDerivAt_log (ne_of_gt hv))).const_mul C
  convert! hp.sub hl using 1
  · ext w
    change w * f (x / w) - C * w * Real.log w =
      w * f (x / w) - C * (w * Real.log w)
    ring
  · dsimp only [qm, id_eq, Function.comp_def]
    field_simp [ne_of_gt hv]
    ring

theorem hasDerivAt_logCorrectedPerspectiveDeriv (f f' f'' : ℝ → ℝ) (x C : ℝ)
    {v : ℝ} (hv : 0 < v) (hf : HasDerivAt f (f' (x / v)) (x / v))
    (hf' : HasDerivAt f' (f'' (x / v)) (x / v)) :
    HasDerivAt (qm f f' x C)
      (zP                                 f'' x C v) v := by
  have hi := hasDerivAt_const_quotient x v hv
  have hfirst := hf.comp v hi
  have hsecond := hi.mul (hf'.comp v hi)
  have hlog := ((Real.hasDerivAt_log (ne_of_gt hv)).add_const 1).const_mul C
  convert! (hfirst.sub hsecond).sub hlog using 1
  dsimp only [zP, Function.comp_apply]
  field_simp [ne_of_gt hv]
  ring

theorem continuousOn_logCorrectedPerspectiveDeriv (f f' : ℝ → ℝ) (x C : ℝ)
    (hx : 0 < x) (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf' : ContinuousOn f' (Ioi 0)) :
    ContinuousOn (qm                           f f' x C) (Ioi 0) := by
  have hi : ContinuousOn (fun v : ℝ => x / v) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hv => ne_of_gt hv)
  have hmap : MapsTo (fun v : ℝ => x / v) (Ioi 0) (Ioi 0) :=
    fun _ hv => div_pos hx hv
  have hcf : ContinuousOn f (Ioi 0) :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hl : ContinuousOn Real.log (Ioi 0) :=
    continuousOn_id.log (fun _ hv => ne_of_gt hv)
  exact ((hcf.comp hi hmap).sub (hi.mul (hf'.comp hi hmap))).sub
    (continuousOn_const.mul (hl.add continuousOn_const))

theorem concaveOn_logCorrectedPerspective (f f' f'' : ℝ → ℝ)
    (x C join : ℝ) (hx : 0 < x) (hjoin : 0 < join)
    (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hcf' : ContinuousOn f' (Ioi 0))
    (hf' : ∀ y, 0 < y → y ≠ join → HasDerivAt f' (f'' y) y)
    (hcurv : ∀ y, 0 < y → y ≠ join → y ^ 2 * f'' y ≤ C) :
    ConcaveOn ℝ (Ioi 0) (logCorrectedPerspective f x C) := by
  have hneq {v : ℝ} (hv : 0 < v) (hvc : v ≠ x / join) : x / v ≠ join := by
    intro heq
    apply hvc
    apply (eq_div_iff (ne_of_gt hjoin)).mpr
    have h := (div_eq_iff (ne_of_gt hv)).mp heq
    linarith
  apply concaveOn_Ioi_of_hasDerivAt2_nonpos_except
    (logCorrectedPerspective f x C) (qm f f' x C)
    (zP f'' x C) 0 (x / join)
  · intro v hv
    exact hasDerivAt_logCorrectedPerspective f f' x C hv (hf _ (div_pos hx hv))
  · exact continuousOn_logCorrectedPerspectiveDeriv f f' x C hx hf hcf'
  · intro v hv hvc
    exact hasDerivAt_logCorrectedPerspectiveDeriv f f' f'' x C hv
      (hf _ (div_pos hx hv)) (hf' _ (div_pos hx hv) (hneq hv hvc))
  · intro v hv hvc
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hcurv _ (div_pos hx hv) (hneq hv hvc))) hv.le

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.PerspectiveInequality
section

namespace OAI

noncomputable section

open scoped BigOperators Topology
open Set Filter

namespace LeanBlast.CourtadeKumar

def zD (b : ℝ) : ℝ := -Real.log (1 - b)

@[simp] theorem logBarrier_zero : zD         0 = 0 := by simp [zD]

theorem hasDerivAt_logBarrier {b : ℝ} (hb : b < 1) :
    HasDerivAt zD         (1 / (1 - b)) b := by
  have h := (((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).log
    (show 1 - b ≠ 0 by linarith)).neg
  convert! h using 1
  simp [neg_div]

theorem lambda_truncated_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k m : ℕ) :
    (1 - z ^ k) * lambda z ≤
      (∑ j ∈ Finset.range k, z ^ j / ((j : ℝ) + 1)) -
      ∑ j ∈ Finset.range m,
        (z ^ k * (z ^ j / ((j : ℝ) + 1)) -
          z ^ (j + k) / ((j : ℝ) + k + 1)) := by
  have hs := hasSum_lambda hz0 hz1
  have ht := (hasSum_nat_add_iff' k).mpr hs
  have hd := (hs.mul_left (z ^ k)).sub ht
  simp only [Nat.cast_add] at hd
  have hnonneg : ∀ j : ℕ,
      0 ≤ z ^ k * (z ^ j / ((j : ℝ) + 1)) -
        z ^ (j + k) / ((j : ℝ) + k + 1) := by
    intro j
    rw [sub_nonneg, ← mul_div_assoc, ← pow_add, Nat.add_comm k j]
    apply div_le_div_of_nonneg_left (pow_nonneg hz0 _) (by positivity)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hp := sum_le_hasSum (Finset.range m) (fun j _ => hnonneg j) hd
  linarith

theorem lambda_cutoff_four {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (1 - b ^ 4) * lambda b ≤
      1 + b / 2 + b ^ 2 / 3 + b ^ 3 / 4 - (4 / 5 : ℝ) * b ^ 4 -
        b ^ 5 / 3 - (4 / 21 : ℝ) * b ^ 6 - b ^ 7 / 8 - (4 / 45 : ℝ) * b ^ 8 := by
  have h := lambda_truncated_upper hb0 hb1 4 5
  norm_num [Finset.sum_range_succ] at h
  nlinarith

private theorem zC                  {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : b ^ 2 < 1 := by
  have h := mul_pos (sub_pos.mpr hb1) (show 0 < 1 + b by linarith)
  nlinarith

theorem lambda_cutoff_two_sq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (1 - b ^ 4) * lambda (b ^ 2) ≤
      1 + b ^ 2 / 2 - (2 / 3 : ℝ) * b ^ 4 - b ^ 6 / 4 - (2 / 15 : ℝ) * b ^ 8 := by
  have h := lambda_truncated_upper (sq_nonneg b) (zC hb0 hb1) 2 3
  norm_num [Finset.sum_range_succ] at h
  nlinarith

def zU (b : ℝ) : ℝ :=
  9 - b - 3 * b ^ 2 - b ^ 3 - 3 * (1 - b ^ 4) * lambda b -
    2 * (1 - b ^ 4) * lambda (b ^ 2)

theorem lambda_polynomial_le_factor {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    4 - (5 / 2 : ℝ) * b - 5 * b ^ 2 - (7 / 4 : ℝ) * b ^ 3 +
      (56 / 15 : ℝ) * b ^ 4 + b ^ 5 + (15 / 14 : ℝ) * b ^ 6 +
      (3 / 8 : ℝ) * b ^ 7 + (8 / 15 : ℝ) * b ^ 8 ≤ zU                     b := by
  unfold zU
  have h1 := lambda_cutoff_four hb0 hb1
  have h2 := lambda_cutoff_two_sq hb0 hb1
  nlinarith

def zl (b : ℝ) : ℝ :=
  3 * zD (b ^ 4) - b ^ 3 * zD b - b ^ 2 * zD (b ^ 2)

def zA (b : ℝ) : ℝ :=
  12 * b ^ 3 / (1 - b ^ 4) - 3 * b ^ 2 * zD b - b ^ 3 / (1 - b) -
    2 * b * zD (b ^ 2) - 2 * b ^ 3 / (1 - b ^ 2)

@[simp] theorem lambdaAuxiliary_zero : zl              0 = 0 := by
  simp [zl]

theorem hasDerivAt_lambdaAuxiliary {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasDerivAt zl              (zA                        b) b := by
  have hb2 := zC hb0 hb1
  have hb4 : b ^ 4 < 1 := by
    have h := zC (sq_nonneg b) hb2
    nlinarith
  have h1 := hasDerivAt_logBarrier hb1
  have h2 := (hasDerivAt_logBarrier hb2).comp b (h := fun t : ℝ => t ^ 2) (hasDerivAt_pow 2 b)
  have h4 := (hasDerivAt_logBarrier hb4).comp b (h := fun t : ℝ => t ^ 4) (hasDerivAt_pow 4 b)
  have hd := ((h4.const_mul 3).sub ((hasDerivAt_pow 3 b).mul h1)).sub
    ((hasDerivAt_pow 2 b).mul h2)
  convert! hd using 1
  simp only [zA, Function.comp_apply]
  ring

theorem lambdaAuxiliaryDerivative_factor {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    zA                        b = b ^ 3 / (1 - b ^ 4) * zU                     b := by
  have hb2 := zC hb0.le hb1
  have hb4 : b ^ 4 < 1 := by
    have h := zC (sq_nonneg b) hb2
    nlinarith
  have hne : b ≠ 0 := hb0.ne'
  have hne2 : b ^ 2 ≠ 0 := pow_ne_zero _ hne
  have h1 : 1 - b ≠ 0 := by linarith
  have h2 : 1 - b ^ 2 ≠ 0 := by linarith
  have h4 : 1 - b ^ 4 ≠ 0 := by linarith
  simp only [zA, zU, zD,
    lambda_of_ne_zero hne, lambda_of_ne_zero hne2]
  field_simp
  ring

theorem lambdaDerivativeFactor_pos {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < zU                     b := by
  have hp := lambdaCertificate_pos hb0 hb1.le
  have hf := lambda_polynomial_le_factor hb0 hb1
  unfold lambdaPolynomial at hp
  linarith

theorem lambdaAuxiliaryDerivative_nonneg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ zA                        b := by
  rw [lambdaAuxiliaryDerivative_factor hb0 hb1]
  have hb4 : b ^ 4 < 1 := by
    have h := zC (sq_nonneg b) (zC hb0.le hb1)
    nlinarith
  exact mul_nonneg (div_nonneg (pow_nonneg hb0.le _) (sub_nonneg.mpr hb4.le))
    (lambdaDerivativeFactor_pos hb0.le hb1).le

theorem monotoneOn_lambdaAuxiliary : MonotoneOn zl              (Ico (0 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun b hb => (hasDerivAt_lambdaAuxiliary hb.1 hb.2).continuousAt.continuousWithinAt)
  · intro b hb
    simp only [interior_Ico, mem_Ioo] at hb
    exact (hasDerivAt_lambdaAuxiliary hb.1.le hb.2).hasDerivWithinAt
  · intro b hb
    simp only [interior_Ico, mem_Ioo] at hb
    exact lambdaAuxiliaryDerivative_nonneg hb.1 hb.2

theorem lambdaAuxiliary_nonneg {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 ≤ zl              b := by
  simpa using monotoneOn_lambdaAuxiliary
    (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hb0, hb1⟩ hb0

theorem lambdaAuxiliary_eq (b : ℝ) :
    zl              b = b ^ 4 * (3 * lambda (b ^ 4) - lambda b - lambda (b ^ 2)) := by
  have hM (z : ℝ) : zD z = z * lambda z := (mul_lambda z).symm
  rw [zl, hM, hM, hM]
  ring

theorem lambda_add_sq_le (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    lambda b + lambda (b ^ 2) ≤ 3 * lambda (b ^ 4) := by
  by_cases hb : b = 0
  · subst b
    norm_num
  have h := lambdaAuxiliary_nonneg hb0 hb1
  rw [lambdaAuxiliary_eq] at h
  have hp : 0 < b ^ 4 := pow_pos (lt_of_le_of_ne hb0 (Ne.symm hb)) _
  have ht := nonneg_of_mul_nonneg_right h hp
  linarith

theorem lambda_sqrt_add_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    lambda (Real.sqrt q) + lambda q ≤ 3 * lambda (q ^ 2) := by
  have hsq := Real.sq_sqrt hq0
  have hq : Real.sqrt q < 1 := by nlinarith [Real.sqrt_nonneg q]
  have h := lambda_add_sq_le (Real.sqrt q) (Real.sqrt_nonneg q) hq
  have hfour : (Real.sqrt q) ^ 4 = q ^ 2 := by nlinarith [sq_nonneg (Real.sqrt q)]
  simpa only [hsq, hfour] using h

theorem concave_perspective_exchange (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Ioi 0) f)
    (w q : ℝ) (hq0 : 0 < q) (hqw : q < w) (hw1 : w ≤ 1) :
    f 1 + f (w - q) ≤ f w + f (1 - q) := by
  let a := q / (1 - w + q)
  let b := (1 - w) / (1 - w + q)
  have hr : 0 < 1 - w + q := by linarith
  have ha : 0 ≤ a := div_nonneg hq0.le hr.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hw1) hr.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hab' : b + a = 1 := by linarith
  have hp1 : a * 1 + b * (w - q) = w := by dsimp [a, b]; field_simp; ring
  have hp2 : b * 1 + a * (w - q) = 1 - q := by dsimp [a, b]; field_simp; ring
  have h1 := hf.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show w - q ∈ Ioi 0 from sub_pos.mpr hqw) ha hb hab
  have h2 := hf.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show w - q ∈ Ioi 0 from sub_pos.mpr hqw) hb ha hab'
  simp only [smul_eq_mul, hp1, hp2] at h1 h2
  calc
    f 1 + f (w - q) = (a * f 1 + b * f (w - q)) +
        (b * f 1 + a * f (w - q)) := by
      calc
        _ = (a + b) * f 1 + (a + b) * f (w - q) := by rw [hab]; ring
        _ = _ := by ring
    _ ≤ f w + f (1 - q) := add_le_add h1 h2

theorem perspective_kernel_upper (f : ℝ → ℝ) (x w q : ℝ)
    (hx : 0 < x) (hq0 : 0 < q) (hqw : q < w) (hw1 : w ≤ 1)
    (hf0 : ∀ t, 0 < t → 0 ≤ f t)
    (hconc : ConcaveOn ℝ (Ioi 0)
      (fun v => v * f (x / v) - (2 / 3 : ℝ) * v * Real.log v)) :
    f x - (1 - q) * f (x / (1 - q)) - w * f (x / w) ≤
      (2 / 3 : ℝ) * ((w - q) * Real.log (w - q) -
        (1 - q) * Real.log (1 - q) - w * Real.log w) := by
  have he := concave_perspective_exchange _ hconc w q hq0 hqw hw1
  have hn : 0 ≤ (w - q) * f (x / (w - q)) :=
    mul_nonneg (sub_nonneg.mpr hqw.le) (hf0 _ (div_pos hx (sub_pos.mpr hqw)))
  simp only [one_mul, div_one, Real.log_one, mul_zero, sub_zero] at he
  nlinarith

theorem lt_weight_of_le_weight_sq {w q : ℝ}
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hq1 : q < 1) (hqw : q ≤ w ^ 2) : q < w := by
  rcases eq_or_lt_of_le hw1 with rfl | hwlt
  · simpa using hq1
  · have hsq : w ^ 2 < w := by nlinarith [mul_pos hw0 (sub_pos.mpr hwlt)]
    exact hqw.trans_lt hsq

theorem lambda_trapezoid_bound (w q : ℝ)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqw : q ≤ w ^ 2) :
    (1 - w) / 3 * (zD (q / w) + zD q) ≤
      q * (1 / w - 1) * lambda (q ^ 2) := by
  have hlt := lt_weight_of_le_weight_sq hw0 hw1 hq1 hqw
  have hqdiv0 : 0 ≤ q / w := div_nonneg hq0 hw0.le
  have hqdiv1 : q / w < 1 := (div_lt_one hw0).mpr hlt
  have hs0 := Real.sqrt_nonneg q
  have hs2 := Real.sq_sqrt hq0
  have hs1 : Real.sqrt q < 1 := by nlinarith
  have hsw : Real.sqrt q ≤ w := by nlinarith
  have hdivsqrt : q / w ≤ Real.sqrt q := by
    apply (div_le_iff₀ hw0).mpr
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsw)]
  have hl1 := monotoneOn_lambda ⟨hqdiv0, hqdiv1⟩ ⟨hs0, hs1⟩ hdivsqrt
  have hl2 : w * lambda q ≤ lambda q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (lambda_nonneg hq0 hq1)]
  have hls := lambda_sqrt_add_le q hq0 hq1
  have hsum : lambda (q / w) + w * lambda q ≤ 3 * lambda (q ^ 2) := by linarith
  have hcoef : 0 ≤ q * (1 - w) / (3 * w) :=
    div_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hw1)) (mul_nonneg (by norm_num) hw0.le)
  have hm := mul_le_mul_of_nonneg_left hsum hcoef
  have hM (z : ℝ) : zD z = z * lambda z := (mul_lambda z).symm
  rw [hM, hM]
  convert! hm using 1 <;> field_simp

theorem perspective_inequality_of_adjusted_concave (f : ℝ → ℝ) (x w q : ℝ)
    (hx : 0 < x) (hw0 : 0 < w) (hw1 : w ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqw : q ≤ w ^ 2) (hf0 : ∀ t, 0 < t → 0 ≤ f t)
    (hconc : ConcaveOn ℝ (Ioi 0)
      (fun v => v * f (x / v) - (2 / 3 : ℝ) * v * Real.log v)) :
    f x - (1 - q) * f (x / (1 - q)) - w * f (x / w) ≤
      q * (1 / w - 1) * lambda (q ^ 2) := by
  rcases eq_or_lt_of_le hq0 with hq | hq
  · subst q
    have hn := mul_nonneg hw0.le (hf0 _ (div_pos hx hw0))
    simpa using neg_nonpos.mpr hn
  have hlt := lt_weight_of_le_weight_sq hw0 hw1 hq1 hqw
  have hk := perspective_kernel_upper f x w q hx hq hlt hw1 hf0 hconc
  have ht := perspective_log_trapezoid q w hq0 hlt hw1
  have hl := lambda_trapezoid_bound w q hw0 hw1 hq0 hq1 hqw
  have hc : (2 / 3 : ℝ) * ((w - q) * Real.log (w - q) -
        (1 - q) * Real.log (1 - q) - w * Real.log w) ≤
      (1 - w) / 3 * (zD         (q / w) + zD         q) := by
    unfold zD
    nlinarith
  exact hk.trans (hc.trans hl)

theorem LSecondDeriv_curvature_bound {x : ℝ} (hx : 0 < x) :
    x ^ 2 * LSecondDeriv x ≤ 2 / 3 := by
  by_cases hxl : x < ell
  · simpa only [LSecondDeriv, if_pos hxl] using L_curvature_bound ⟨hx, hxl⟩
  · simp only [LSecondDeriv, if_neg hxl, mul_zero]
    norm_num

theorem concaveOn_L_logCorrectedPerspective (x : ℝ) (hx : 0 < x) :
    ConcaveOn ℝ (Ioi 0)
      (fun v => v * L (x / v) - (2 / 3 : ℝ) * v * Real.log v) := by
  exact concaveOn_logCorrectedPerspective L LDeriv LSecondDeriv x (2 / 3) ell
    hx ell_pos (fun y hy => hasDerivAt_L hy) continuousOn_LDeriv
    (fun y hy hne => hasDerivAt_LDeriv hy hne)
    (fun y hy _ => LSecondDeriv_curvature_bound hy)

theorem perspective_inequality (x w q : ℝ)
    (hx : 0 < x) (hw0 : 0 < w) (hw1 : w ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hqw : q ≤ w ^ 2) :
    L x - (1 - q) * L (x / (1 - q)) - w * L (x / w) ≤
      q * (1 / w - 1) * lambda (q ^ 2) :=
  perspective_inequality_of_adjusted_concave L x w q hx hw0 hw1 hq0 hq1 hqw
    (fun _ ht => L_nonneg ht) (concaveOn_L_logCorrectedPerspective x hx)

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.MonotoneDissipation
section

namespace OAI

noncomputable section

open scoped BigOperators
open Set

namespace LeanBlast.CourtadeKumar

theorem qR.restrict {n : ℕ} {g : Cube (n + 1) → ℝ}
    (hg : qR           g) (b : Bool) : qR           (restrict g b) := by
  intro x y hxy
  apply hg
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact hxy j

theorem qR.pairHalfDifference_nonneg {n : ℕ} {g : Cube (n + 1) → ℝ}
    (hg : qR           g) (x : Cube n) : 0 ≤ qE                 g x := by
  have horder : CourtadeKumar.restrict g false x ≤ CourtadeKumar.restrict g true x := by
    apply hg
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact le_rfl
  exact div_nonneg (sub_nonneg.mpr horder) (by norm_num)

theorem qb                      {m : ℝ} (hm : |m| < 1) : 0 < 1 - m ^ 2 := by
  have hsq := (sq_lt_sq₀ (abs_nonneg m) (by norm_num : (0 : ℝ) ≤ 1)).mpr hm
  rw [sq_abs] at hsq
  nlinarith

theorem scalar_meanVariance_le_one (m : ℝ) : 1 - m ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg m]

theorem qI.meanVariance_pos {n : ℕ} {g : Cube n → ℝ}
    (hg : qI g) : 0 < qF g :=
  qb (abs_lt.mpr hg.cubeAverage)

theorem qI.entropyAverage_pos {n : ℕ} {g : Cube n → ℝ}
    (hg : qI         g) : 0 < qD             g := by
  have h := ze (fun x => entropy_pos (hg x))
  simpa only [cubeAverage_const, qD] using h

theorem average_one_sub_sq_le_meanVariance {n : ℕ} (a : Cube n → ℝ) :
    cubeAverage (fun x => 1 - (a x) ^ 2) ≤ qF           a := by
  rw [zF]
  linarith [cubeVariance_nonneg a]

theorem monotone_pair_average_geometry {n : ℕ} (a b : Cube n → ℝ)
    (hdom : ∀ x, |a x| + |b x| < 1) (hb : ∀ x, 0 ≤ b x) :
    |cubeAverage a| < 1 ∧ 0 ≤ cubeAverage b ∧
      cubeAverage b < 1 - |cubeAverage a| ∧
      0 < cubeAverage (fun x => 1 - (a x) ^ 2) ∧
      cubeAverage (fun x => 1 - (a x) ^ 2) ≤ 1 - (cubeAverage a) ^ 2 ∧
      cubeAverage b ≤ cubeAverage (fun x => 1 - (a x) ^ 2) := by
  have ha : qI         a := by
    intro x
    apply abs_lt.mp
    linarith [hdom x, abs_nonneg (b x)]
  have hm : |cubeAverage a| < 1 := abs_lt.mpr ha.cubeAverage
  have hk : 0 ≤ cubeAverage b := cubeAverage_nonneg hb
  have hplus : cubeAverage a + cubeAverage b < 1 := by
    have h := ze             (g := fun x => a x + b x) (h := fun _ => 1) (by
      intro x
      have hd := hdom x
      rw [abs_of_nonneg (hb x)] at hd
      linarith [le_abs_self (a x)])
    simpa only [zo, cubeAverage_const] using h
  have hminus : -cubeAverage a + cubeAverage b < 1 := by
    have h := ze             (g := fun x => -a x + b x) (h := fun _ => 1) (by
      intro x
      have hd := hdom x
      rw [abs_of_nonneg (hb x)] at hd
      linarith [neg_le_abs (a x)])
    simpa only [zo, cubeAverage_neg, cubeAverage_const] using h
  have hkm : cubeAverage b < 1 - |cubeAverage a| := by
    by_cases hm0 : 0 ≤ cubeAverage a
    · rw [abs_of_nonneg hm0]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hm0)]
      linarith
  have hW : 0 < cubeAverage (fun x => 1 - (a x) ^ 2) := by
    have h := ze (fun x => qb (abs_lt.mpr (ha x)))
    simpa only [cubeAverage_const] using h
  have hkW : cubeAverage b ≤ cubeAverage (fun x => 1 - (a x) ^ 2) := by
    apply cubeAverage_mono
    intro x
    have hd := hdom x
    rw [abs_of_nonneg (hb x)] at hd
    have ha1 : |a x| ≤ 1 := (abs_lt.mpr (ha x)).le
    have hasq : |a x| ^ 2 ≤ |a x| := by
      nlinarith [mul_nonneg (abs_nonneg (a x)) (sub_nonneg.mpr ha1)]
    nlinarith [sq_abs (a x)]
  exact ⟨hm, hk, hkm, hW, average_one_sub_sq_le_meanVariance a, hkW⟩

theorem halfDifference_sq_lt_meanVariance {m k : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|) :
    k ^ 2 < 1 - m ^ 2 := by
  have hsq := (sq_lt_sq₀ hk (sub_nonneg.mpr hm.le)).mpr hkm
  have ha : |m| ^ 2 ≤ |m| := by
    nlinarith [mul_nonneg (abs_nonneg m) (sub_nonneg.mpr hm.le)]
  nlinarith [sq_abs m]

theorem zW {m k W : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|)
    (hW : 0 < W) (hWA : W ≤ 1 - m ^ 2) (hkW : k ≤ W) :
    0 ≤ k ^ 2 / (1 - m ^ 2) ∧ k ^ 2 / (1 - m ^ 2) < 1 ∧
      0 < W / (1 - m ^ 2) ∧ W / (1 - m ^ 2) ≤ 1 ∧
      k ^ 2 / (1 - m ^ 2) ≤ (W / (1 - m ^ 2)) ^ 2 := by
  have hA := qb hm
  have hA1 := scalar_meanVariance_le_one m
  refine ⟨div_nonneg (sq_nonneg _) hA.le,
    (div_lt_one hA).mpr (halfDifference_sq_lt_meanVariance hm hk hkm),
    div_pos hW hA, (div_le_one hA).mpr hWA, ?_⟩
  have hk2W2 : k ^ 2 ≤ W ^ 2 := (sq_le_sq₀ hk hW.le).mpr hkW
  have hk2A : k ^ 2 * (1 - m ^ 2) ≤ W ^ 2 := by
    calc
      k ^ 2 * (1 - m ^ 2) ≤ k ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hA1 (sq_nonneg _)
      _ = k ^ 2 := mul_one _
      _ ≤ W ^ 2 := hk2W2
  rw [div_pow]
  apply (div_le_div_iff₀ hA (sq_pos_of_pos hA)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hk2A hA.le]

theorem meanSquare_ratio_le_jensen_ratio {m k : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|) :
    k ^ 2 / (1 - m ^ 2) ≤ k / (1 + |m|) := by
  have hA := qb hm
  have hden : 0 < 1 + |m| := by positivity
  apply (div_le_div_iff₀ hA hden).mpr
  have hprod := mul_le_mul_of_nonneg_left hkm.le
    (mul_nonneg hk hden.le)
  rw [← sq_abs m]
  nlinarith [hprod]

theorem jensen_ratio_mem_unit_interval {m k : ℝ}
    (hk : 0 ≤ k) (hkm : k < 1 - |m|) :
    0 ≤ k / (1 + |m|) ∧ k / (1 + |m|) < 1 := by
  have hden : 0 < 1 + |m| := by positivity
  refine ⟨div_nonneg hk hden.le, (div_lt_one hden).mpr ?_⟩
  linarith [abs_nonneg m]

theorem normalized_variance_gap_nonneg {q w : ℝ}
    (hq : 0 ≤ q) (hw : 0 < w) (hw1 : w ≤ 1) :
    0 ≤ q * (1 / w - 1) := by
  have hinv : 1 ≤ 1 / w := (le_div_iff₀ hw).mpr (by simpa using hw1)
  exact mul_nonneg hq (sub_nonneg.mpr hinv)

theorem normalized_variance_gap_identity {A W k : ℝ} (hA : A ≠ 0) (hW : W ≠ 0) :
    k ^ 2 / W - k ^ 2 / A = (k ^ 2 / A) * (1 / (W / A) - 1) := by
  field_simp

theorem normalized_jensen_correction_le {m k W V : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|)
    (hW : 0 < W) (hWA : W ≤ 1 - m ^ 2) (hkW : k ≤ W)
    (hV : k ^ 2 / W - k ^ 2 / (1 - m ^ 2) ≤ V) :
    (k ^ 2 / (1 - m ^ 2)) * (1 / (W / (1 - m ^ 2)) - 1) *
        lambda ((k ^ 2 / (1 - m ^ 2)) ^ 2) ≤
      V * lambda ((k / (1 + |m|)) ^ 2) := by
  obtain ⟨hq, hq1, hw, hw1, _⟩ :=
    zW hm hk hkm hW hWA hkW
  obtain ⟨hs, hs1⟩ := jensen_ratio_mem_unit_interval hk hkm
  have hq2 : (k ^ 2 / (1 - m ^ 2)) ^ 2 < 1 := by nlinarith
  have hs2 : (k / (1 + |m|)) ^ 2 < 1 := by nlinarith
  have hqs : (k ^ 2 / (1 - m ^ 2)) ^ 2 ≤ (k / (1 + |m|)) ^ 2 :=
    (sq_le_sq₀ hq hs).mpr (meanSquare_ratio_le_jensen_ratio hm hk hkm)
  have hB := normalized_variance_gap_nonneg hq hw hw1
  have hBV : (k ^ 2 / (1 - m ^ 2)) * (1 / (W / (1 - m ^ 2)) - 1) ≤ V := by
    rwa [← normalized_variance_gap_identity (qb hm).ne' hW.ne']
  have hlambda := monotoneOn_lambda ⟨sq_nonneg _, hq2⟩ ⟨sq_nonneg _, hs2⟩ hqs
  exact mul_le_mul hBV hlambda (lambda_nonneg (sq_nonneg _) hq2) (hB.trans hBV)

theorem scaled_perspective_bound (F : ℝ → ℝ) {A W k h B : ℝ}
    (hA : 0 < A) (hA1 : A ≤ 1) (hW : 0 < W) (hAk : 0 < A - k ^ 2)
    (hB : 0 ≤ B)
    (hperspective : F (h / A) - (1 - k ^ 2 / A) * F ((h / A) / (1 - k ^ 2 / A)) -
      (W / A) * F ((h / A) / (W / A)) ≤ B) :
    A * F (h / A) - (A - k ^ 2) * F (h / (A - k ^ 2)) - W * F (h / W) ≤ B := by
  have harg1 : (h / A) / (1 - k ^ 2 / A) = h / (A - k ^ 2) := by
    have hden : 1 - k ^ 2 / A = (A - k ^ 2) / A := by field_simp
    rw [hden]
    field_simp
  have harg2 : (h / A) / (W / A) = h / W := by field_simp
  rw [harg1, harg2] at hperspective
  have hscaled := mul_le_mul_of_nonneg_left hperspective hA.le
  have hcoef1 : A * (1 - k ^ 2 / A) = A - k ^ 2 := by field_simp
  have hcoef2 : A * (W / A) = W := by field_simp
  have hleft : A * (F (h / A) - (1 - k ^ 2 / A) * F (h / (A - k ^ 2)) -
      (W / A) * F (h / W)) =
      A * F (h / A) - (A - k ^ 2) * F (h / (A - k ^ 2)) - W * F (h / W) := by
    rw [mul_sub, mul_sub, ← mul_assoc, hcoef1, ← mul_assoc, hcoef2]
  rw [hleft] at hscaled
  exact hscaled.trans (by nlinarith)

theorem monotone_dissipation_step_algebra (F : ℝ → ℝ)
    {S Jm A k h W B Drestr Dpair : ℝ}
    (hrestr : 2 * (S - Jm) + (A - k ^ 2) * F (h / (A - k ^ 2)) ≤ Drestr)
    (hpair : W * F (h / W) + B ≤ Dpair - 2 * Jm)
    (hperspective : A * F (h / A) - (A - k ^ 2) * F (h / (A - k ^ 2)) -
      W * F (h / W) ≤ B) :
    2 * S + A * F (h / A) ≤ Drestr + Dpair := by
  linarith

theorem monotone_pair_correction {m k W h Je Jm V Dpair : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|)
    (hW : 0 < W) (hWA : W ≤ 1 - m ^ 2) (hkW : k ≤ W)
    (hV : k ^ 2 / W - k ^ 2 / (1 - m ^ 2) ≤ V)
    (hnormalized : W * L (h / W) ≤ Dpair - 2 * Je)
    (hgap : V * lambda ((k / (1 + |m|)) ^ 2) ≤ 2 * (Je - Jm)) :
    W * L (h / W) +
        (k ^ 2 / (1 - m ^ 2)) * (1 / (W / (1 - m ^ 2)) - 1) *
          lambda ((k ^ 2 / (1 - m ^ 2)) ^ 2) ≤ Dpair - 2 * Jm := by
  have hcorrection := normalized_jensen_correction_le hm hk hkm hW hWA hkW hV
  linarith

theorem monotone_dissipation_step_of_perspective
    {m k W h S Je Jm V Drestr Dpair : ℝ}
    (hm : |m| < 1) (hk : 0 ≤ k) (hkm : k < 1 - |m|)
    (hW : 0 < W) (hWA : W ≤ 1 - m ^ 2) (hkW : k ≤ W)
    (hV : k ^ 2 / W - k ^ 2 / (1 - m ^ 2) ≤ V)
    (hrestr : 2 * (S - Jm) + (1 - m ^ 2 - k ^ 2) *
      L (h / (1 - m ^ 2 - k ^ 2)) ≤ Drestr)
    (hnormalized : W * L (h / W) ≤ Dpair - 2 * Je)
    (hgap : V * lambda ((k / (1 + |m|)) ^ 2) ≤ 2 * (Je - Jm))
    (hperspective : L (h / (1 - m ^ 2)) -
      (1 - k ^ 2 / (1 - m ^ 2)) *
        L ((h / (1 - m ^ 2)) / (1 - k ^ 2 / (1 - m ^ 2))) -
      (W / (1 - m ^ 2)) * L ((h / (1 - m ^ 2)) / (W / (1 - m ^ 2))) ≤
      (k ^ 2 / (1 - m ^ 2)) * (1 / (W / (1 - m ^ 2)) - 1) *
        lambda ((k ^ 2 / (1 - m ^ 2)) ^ 2)) :
    2 * S + (1 - m ^ 2) * L (h / (1 - m ^ 2)) ≤ Drestr + Dpair := by
  have hA := qb hm
  have hAk : 0 < 1 - m ^ 2 - k ^ 2 := by
    linarith [halfDifference_sq_lt_meanVariance hm hk hkm]
  obtain ⟨hq, hq1, hw, hw1, _⟩ :=
    zW hm hk hkm hW hWA hkW
  have hq2 : (k ^ 2 / (1 - m ^ 2)) ^ 2 < 1 := by nlinarith
  have hB := mul_nonneg (normalized_variance_gap_nonneg hq hw hw1)
    (lambda_nonneg (sq_nonneg _) hq2)
  have hp := scaled_perspective_bound L hA (scalar_meanVariance_le_one m) hW hAk hB
    hperspective
  have hc := monotone_pair_correction hm hk hkm hW hWA hkW hV hnormalized hgap
  exact monotone_dissipation_step_algebra L hrestr hc hp

theorem two_point_perspective_jensen (F : ℝ → ℝ)
    (hF : ConvexOn ℝ (Ioi 0) F) {A₀ A₁ H₀ H₁ : ℝ}
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) :
    ((A₁ + A₀) / 2) * F (((H₁ + H₀) / 2) / ((A₁ + A₀) / 2)) ≤
      (A₁ * F (H₁ / A₁) + A₀ * F (H₀ / A₀)) / 2 := by
  have hsum : 0 < A₁ + A₀ := add_pos hA₁ hA₀
  have hweights : A₁ / (A₁ + A₀) + A₀ / (A₁ + A₀) = 1 := by field_simp
  have hJ := hF.2 (show H₁ / A₁ ∈ Ioi 0 from div_pos hH₁ hA₁)
    (show H₀ / A₀ ∈ Ioi 0 from div_pos hH₀ hA₀)
    (div_nonneg hA₁.le hsum.le) (div_nonneg hA₀.le hsum.le) hweights
  simp only [smul_eq_mul] at hJ
  have harg : A₁ / (A₁ + A₀) * (H₁ / A₁) +
      A₀ / (A₁ + A₀) * (H₀ / A₀) = (H₁ + H₀) / (A₁ + A₀) := by
    field_simp
  rw [harg] at hJ
  have hhalf : ((H₁ + H₀) / 2) / ((A₁ + A₀) / 2) =
      (H₁ + H₀) / (A₁ + A₀) := by field_simp
  rw [hhalf]
  have hscaled := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (A₁ + A₀) / 2 by positivity)
  have hright : (A₁ + A₀) / 2 *
      (A₁ / (A₁ + A₀) * F (H₁ / A₁) + A₀ / (A₁ + A₀) * F (H₀ / A₀)) =
      (A₁ * F (H₁ / A₁) + A₀ * F (H₀ / A₀)) / 2 := by
    field_simp
  rwa [hright] at hscaled

theorem monotone_dissipation_zero (g : Cube 0 → ℝ) (hg : qI g) :
    2 * qA g +
      qF           g * L (qD             g / qF           g) ≤ qO          g := by
  have hA : 0 < qF g := hg.meanVariance_pos
  have hscalar := ell_mul_one_sub_sq_le_entropy
    (abs_lt.mpr (hg (fun _ => false))).le
  have hratio : ell ≤ qD             g / qF           g := by
    apply (le_div_iff₀ hA).mpr
    simpa only [qD, qF, cubeAverage_zeroDim] using hscalar
  rw [informationDeficit_dim_zero, dissipation_dim_zero, zs hratio]
  simp

theorem averaged_normalized_pair_of_pointwise
    (hconvex : ConvexOn ℝ (Ioi 0) L)
    (hpair : ∀ a b : ℝ, |a| + |b| < 1 →
      (1 - a ^ 2) * L (((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2)) ≤
        qL a b - 2 * qC a b)
    {n : ℕ} (g : Cube (n + 1) → ℝ) (hg : qI g) :
    cubeAverage (fun x => 1 - (pairMean g x) ^ 2) *
        L (qD g / cubeAverage (fun x => 1 - (pairMean g x) ^ 2)) ≤
      cubeAverage (fun x => qL (pairMean g x) (qE g x)) -
        2 * cubeAverage (fun x => qC             (pairMean g x) (qE                 g x)) := by
  let A : Cube n → ℝ := fun x => 1 - (pairMean g x) ^ 2
  let H : Cube n → ℝ := fun x =>
    (entropy (pairMean g x + qE g x) +
      entropy (pairMean g x - qE g x)) / 2
  have hA : ∀ x, 0 < A x := fun x =>
    qb (abs_lt.mpr (hg.pairMean x))
  have hH : ∀ x, 0 < H x := by
    intro x
    dsimp [H]
    rw [pairMean_add_halfDifference, pairMean_sub_halfDifference]
    exact div_pos (add_pos (entropy_pos (hg.restrict true x))
      (entropy_pos (hg.restrict false x))) (by norm_num)
  have hHavg : cubeAverage H = qD             g := by
    dsimp [H]
    simp only [pairMean_add_halfDifference, pairMean_sub_halfDifference]
    rw [cubeAverage_half_sum]
    exact (entropyAverage_split g).symm
  have hJ := cubeAverage_perspective_jensen L hconvex A H hA hH
  rw [hHavg] at hJ
  have hpoint := cubeAverage_mono (fun x => hpair _ _ (hg.pairDomain x))
  have hcombined := hJ.trans hpoint
  simpa only [A, qp, cubeAverage_smul] using hcombined

theorem restricted_monotone_dissipation_lower
    (hconvex : ConvexOn ℝ (Ioi 0) L)
    {n : ℕ} (g : Cube (n + 1) → ℝ) (hg : qI g)
    (htrue : 2 * qA (restrict g true) +
      qF (restrict g true) *
        L (qD (restrict g true) / qF (restrict g true)) ≤
      qO (restrict g true))
    (hfalse : 2 * qA (restrict g false) +
      qF (restrict g false) *
        L (qD (restrict g false) / qF (restrict g false)) ≤
      qO (restrict g false)) :
    2 * (qA g - qC (cubeAverage (pairMean g))
        (cubeAverage (qE g))) +
      (qF g - (cubeAverage (qE g)) ^ 2) *
        L (qD g / (qF g - (cubeAverage (qE g)) ^ 2)) ≤
      (qO          (restrict g true) + qO          (restrict g false)) / 2 := by
  have hJ := two_point_perspective_jensen L hconvex
    (hg.restrict false).meanVariance_pos (hg.restrict true).meanVariance_pos
    (hg.restrict false).entropyAverage_pos (hg.restrict true).entropyAverage_pos
  rw [meanVariance_split, ← entropyAverage_split g] at hJ
  have hS := informationDeficit_split g
  linarith

theorem monotone_dissipation_from_scalar_lemmas
    (hconvex : ConvexOn ℝ (Ioi 0) L)
    (hpair : ∀ a b : ℝ, |a| + |b| < 1 →
      (1 - a ^ 2) * L (((entropy (a + b) + entropy (a - b)) / 2) / (1 - a ^ 2)) ≤
        qL a b - 2 * qC a b)
    (hperspective : ∀ x w q : ℝ, 0 < x → 0 < w → w ≤ 1 → 0 ≤ q → q < 1 → q ≤ w ^ 2 →
      L x - (1 - q) * L (x / (1 - q)) - w * L (x / w) ≤
        q * (1 / w - 1) * lambda (q ^ 2)) :
    ∀ {n : ℕ} (g : Cube n → ℝ), qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO          g := by
  intro n
  induction n with
  | zero =>
      intro g hg _
      exact monotone_dissipation_zero g hg
  | succ n ih =>
      intro g hg hmono
      let a := pairMean g
      let b := qE g
      have hdom : ∀ x, |a x| + |b x| < 1 := hg.pairDomain
      have hb : ∀ x, 0 ≤ b x := hmono.pairHalfDifference_nonneg
      obtain ⟨hm, hk, hkm, hW, hWA, hkW⟩ := monotone_pair_average_geometry a b hdom hb
      have htrue := ih (restrict g true) (hg.restrict true) (hmono.restrict true)
      have hfalse := ih (restrict g false) (hg.restrict false) (hmono.restrict false)
      have hrestr := restricted_monotone_dissipation_lower hconvex g hg htrue hfalse
      have hrestr' :
          2 * (qA g - qC (cubeAverage a) (cubeAverage b)) +
          (1 - (cubeAverage a) ^ 2 - (cubeAverage b) ^ 2) *
            L (qD g / (1 - (cubeAverage a) ^ 2 - (cubeAverage b) ^ 2)) ≤
          (qO          (restrict g true) + qO          (restrict g false)) / 2 := by
        simpa only [a, b, qF, cubeAverage_pairMean] using hrestr
      have hnorm := averaged_normalized_pair_of_pointwise hconvex hpair g hg
      have hgap := pair_jensen_gap_strengthened a b hdom hb
      have hV := pair_variance_gap_lower_bound a b hdom
      obtain ⟨hq, hq1, hw, hw1, hqw⟩ :=
        zW hm hk hkm hW hWA hkW
      have hx : 0 < qD g / (1 - (cubeAverage a) ^ 2) :=
        div_pos hg.entropyAverage_pos (qb hm)
      have hp := hperspective _ _ _ hx hw hw1 hq hq1 hqw
      have hfinal := monotone_dissipation_step_of_perspective hm hk hkm hW hWA hkW
        hV hrestr' hnorm hgap hp
      rw [dissipation_split g]
      simpa only [a, b, qF, cubeAverage_pairMean] using hfinal

theorem monotone_dissipation {n : ℕ} (g : Cube n → ℝ)
    (hg : qI g) (hmono : qR g) :
    2 * qA g + qF g * L (qD g / qF g) ≤
      qO          g := by
  exact monotone_dissipation_from_scalar_lemmas convexOn_L
    (fun _ _ hab => normalized_pair_bound hab) perspective_inequality g hg hmono

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.GeneralDissipation
section

namespace OAI

open Set

namespace LeanBlast.CourtadeKumar

theorem function_increment_le_of_lipschitz_deriv
    (F : ℝ → ℝ) (C : ℝ)
    (hcont : ContinuousOn F (Ici 0))
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ F x)
    (hlip : ∀ x y : ℝ, 0 < x → 0 < y →
      |deriv F x - deriv F y| ≤ C * |x - y|)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x)
    {Je Jm Sa : ℝ} (hJm : 0 ≤ Jm) (hJe : Jm ≤ Je) (hSa : 0 ≤ Sa) :
    F (Je + Sa) - F (Je + Sa - Jm) ≤ F Je + C * Jm * Sa := by
  let G : ℝ → ℝ := fun t => F (Je + t) - F (Je - Jm + t)
  have hJe0 : 0 ≤ Je := hJm.trans hJe
  have hbase : 0 ≤ Je - Jm := sub_nonneg.mpr hJe
  have hGcont : ContinuousOn G (Ici 0) := by
    apply ContinuousOn.sub
    · exact hcont.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => add_nonneg hJe0 ht)
    · exact hcont.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => add_nonneg hbase ht)
  have hGderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt G (deriv F (Je + t) - deriv F (Je - Jm + t)) t := by
    intro t ht
    exact ((hdiff (Je + t) (add_pos_of_nonneg_of_pos hJe0 ht)).hasDerivAt.comp_const_add Je t).sub
      ((hdiff (Je - Jm + t) (add_pos_of_nonneg_of_pos hbase ht)).hasDerivAt.comp_const_add
        (Je - Jm) t)
  have hGdiff : DifferentiableOn ℝ G (interior (Ici 0)) := by
    intro t ht
    have ht0 : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    exact (hGderiv t ht0).differentiableAt.differentiableWithinAt
  have hGbound : ∀ t ∈ interior (Ici 0), deriv G t ≤ C * Jm := by
    intro t ht
    have ht0 : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
    rw [(hGderiv t ht0).deriv]
    calc
      _ ≤ |deriv F (Je + t) - deriv F (Je - Jm + t)| := le_abs_self _
      _ ≤ C * |(Je + t) - (Je - Jm + t)| :=
        hlip _ _ (add_pos_of_nonneg_of_pos hJe0 ht0) (add_pos_of_nonneg_of_pos hbase ht0)
      _ = C * Jm := by rw [show (Je + t) - (Je - Jm + t) = Jm by ring, abs_of_nonneg hJm]
  have hstep := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    hGcont hGdiff hGbound 0 (by simp) Sa hSa hSa
  simp only [G, add_zero, sub_zero] at hstep
  rw [show Je - Jm + Sa = Je + Sa - Jm by ring] at hstep
  linarith [hnonneg (Je - Jm) hbase]

theorem general_dissipation_step_algebra (F : ℝ → ℝ)
    {S Je Jm Sa V Drestr Dpair : ℝ}
    (hrestr : 2 * (S - Jm) + F (S - Jm) ≤ Drestr)
    (hpair : F Je + V ≤ Dpair - 2 * Jm)
    (hvariance : Jm * Sa / ell ≤ V)
    (hincrement : F S - F (S - Jm) ≤ F Je + Jm * Sa / ell) :
    2 * S + F S ≤ Drestr + Dpair := by
  linarith

theorem restriction_bound_of_convex (F : ℝ → ℝ)
    (hF : ConvexOn ℝ (Ici 0) F) {S₁ S₀ D₁ D₀ : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₀ : 0 ≤ S₀)
    (hD₁ : 2 * S₁ + F S₁ ≤ D₁) (hD₀ : 2 * S₀ + F S₀ ≤ D₀) :
    2 * ((S₁ + S₀) / 2) + F ((S₁ + S₀) / 2) ≤ (D₁ + D₀) / 2 := by
  have hmid := hF.2 hS₁ hS₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * S₁ + (1 / 2 : ℝ) * S₀ = (S₁ + S₀) / 2 by ring] at hmid
  linarith

theorem averaged_remainder_bound {n : ℕ} (F : ℝ → ℝ)
    (hF : ConvexOn ℝ (Ici 0) F) (J d : Cube n → ℝ)
    (hJ : ∀ x, 0 ≤ J x) (hpoint : ∀ x, F (J x) ≤ d x - 2 * J x)
    {Jm V : ℝ} (hgap : V ≤ 2 * (cubeAverage J - Jm)) :
    F (cubeAverage J) + V ≤ cubeAverage d - 2 * Jm := by
  have havg : cubeAverage (fun x => F (J x)) ≤ cubeAverage (fun x => d x - 2 * J x) := by
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpoint x)) (by positivity)
  have hidentity : cubeAverage (fun x => d x - 2 * J x) =
      cubeAverage d - 2 * cubeAverage J := by
    simp [cubeAverage, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  rw [hidentity] at havg
  have hjensen := convexOn_cubeAverage_le F hF J hJ
  linarith

theorem general_dissipation_of_K_estimates
    (hconvex : ConvexOn ℝ (Ici 0) K)
    (hincrement : ∀ {Je Jm Sa : ℝ}, 0 ≤ Jm → Jm ≤ Je → 0 ≤ Sa →
      K (Je + Sa) - K (Je + Sa - Jm) ≤ K Je + Jm * Sa / ell)
    (hpoint : ∀ (a b : ℝ), |a| + |b| < 1 →
      K (qC a b) ≤ qL a b - 2 * qC a b) :
    ∀ {n : ℕ} (g : Cube n → ℝ), qI g →
      2 * qA                 g + K (qA                 g) ≤ qO          g := by
  intro n
  induction n with
  | zero =>
      intro g _
      simp
  | succ n ih =>
      intro g hg
      let a := pairMean g
      let b := qE g
      let J := fun x => qC (a x) (b x)
      let Je := cubeAverage J
      let Jm := qC (cubeAverage a) (cubeAverage b)
      let Sa := qA a
      let V := cubeAverage (fun x => (b x) ^ 2 / (1 - (a x) ^ 2)) -
        (cubeAverage b) ^ 2 / (1 - (cubeAverage a) ^ 2)
      have hdom : ∀ x, |a x| + |b x| < 1 := hg.pairDomain
      have hSa : 0 ≤ Sa := qj hg.pairMean
      have hJm : 0 ≤ Jm := pairEntropyGap_nonneg _ _ (cubeAverage_pairDomain hdom)
      have hJmJe : Jm ≤ Je := pair_jensen_gap_nonneg a b hdom
      have hrestr := restriction_bound_of_convex K hconvex
        (qj (hg.restrict true))
        (qj (hg.restrict false))
        (ih (restrict g true) (hg.restrict true))
        (ih (restrict g false) (hg.restrict false))
      rw [informationDeficit_split] at hrestr
      have hpairavg : K Je + V ≤
          cubeAverage (fun x => qL (a x) (b x)) - 2 * Jm :=
        averaged_remainder_bound K hconvex J (fun x => qL (a x) (b x))
          (fun x => pairEntropyGap_nonneg _ _ (hdom x))
          (fun x => hpoint _ _ (hdom x)) (pair_jensen_gap a b hdom)
      have hvariance : Jm * Sa / ell ≤ V := entropy_product_le_variance_gap a b hdom
      have hinc := hincrement hJm hJmJe hSa
      have hS : qA                 g = Je + Sa := by
        dsimp only [Je, J, Sa, a, b]
        rw [informationDeficit_eq_pairMean_add]
        ring
      rw [← hS] at hinc
      have htotal := general_dissipation_step_algebra K hrestr hpairavg hvariance hinc
      rw [dissipation_split]
      exact htotal

theorem K_increment {Je Jm Sa : ℝ}
    (hJm : 0 ≤ Jm) (hJe : Jm ≤ Je) (hSa : 0 ≤ Sa) :
    K (Je + Sa) - K (Je + Sa - Jm) ≤ K Je + Jm * Sa / ell := by
  have h := function_increment_le_of_lipschitz_deriv K (1 / ell) continuousOn_K
    (fun x hx => (hasDerivAt_K hx.le).differentiableAt)
    (fun x y hx hy => by
      rw [(hasDerivAt_K hx.le).deriv, (hasDerivAt_K hy.le).deriv]
      exact KDeriv_lipschitz x y)
    (fun x _ => K_nonneg x) hJm hJe hSa
  calc
    _ ≤ K Je + (1 / ell) * Jm * Sa := h
    _ = K Je + Jm * Sa / ell := by ring

theorem general_dissipation {n : ℕ} (g : Cube n → ℝ) (hg : qI g) :
    2 * qA                 g + K (qA                 g) ≤ qO          g := by
  apply general_dissipation_of_K_estimates convexOn_K K_increment ?_ g hg
  intro a b hdom
  exact (K_le_rGap (pairEntropyGap_nonneg a b hdom) (pairEntropyGap_lt_ell a b hdom)).trans
    (rGap_pairEntropyGap_le a b hdom)

theorem small_information_dissipation {n : ℕ} (g : Cube n → ℝ) (hg : qI g)
    (hS : qA                 g ≤ s0) : r (qA                 g) ≤ qO          g := by
  have h := general_dissipation g hg
  rw [K_eq_rGap_nonneg (qj hg) hS, rGap] at h
  linarith

end LeanBlast.CourtadeKumar

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Comparison
section

namespace OAI

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace LeanBlast.CourtadeKumar

theorem za
    {f g f' g' : ℝ → ℝ} {a b δ : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hderiv : ∀ t ∈ Ico a b, g t ≤ f t → f' t ≤ g' t)
    (hδ : 0 ≤ δ) (ha : f a ≤ g a + δ) :
    ∀ t ∈ Icc a b, f t ≤ g t + δ := by
  have hfcont : ContinuousOn f (Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g (Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hpert : ∀ t ∈ Icc a b, ∀ ε > 0,
      f t ≤ g t + δ + ε * (t - a) := by
    intro t ht ε hε
    apply image_le_of_deriv_right_lt_deriv_boundary' hfcont
      (fun x hx => (hf x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
      (B := fun x => g x + δ + ε * (x - a))
      (B' := fun x => g' x + ε)
    · simpa using ha
    · exact (hgcont.add continuousOn_const).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    · intro x hx
      convert! (((hg x ⟨hx.1, hx.2.le⟩).add_const δ).add
        (((hasDerivAt_id x).sub_const a).const_mul ε)).hasDerivWithinAt using 1
      simp
    · intro x hx heq
      have hnonneg : 0 ≤ ε * (x - a) := mul_nonneg hε.le (sub_nonneg.mpr hx.1)
      have hgf : g x ≤ f x := by rw [heq]; linarith
      have hd := hderiv x hx hgf
      linarith
    · exact ht
  intro t ht
  have hc : ContinuousWithinAt (fun ε : ℝ => g t + δ + ε * (t - a)) (Ioi 0) 0 := by
    fun_prop
  convert! continuousWithinAt_const.closure_le _ hc (hpert t ht) using 1 <;> simp

theorem le_of_deriv_le_on_above
    {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hderiv : ∀ t ∈ Ico a b, g t ≤ f t → f' t ≤ g' t)
    (ha : f a ≤ g a) : ∀ t ∈ Icc a b, f t ≤ g t := by
  simpa only [add_zero] using
    za                                      hf hg hderiv (δ := 0) le_rfl (by simpa using ha)

theorem le_of_deriv_le_on_above_of_tendsto
    {f g f' g' : ℝ → ℝ} {l : ℝ}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hg : ∀ t, 0 < t → HasDerivAt g (g' t) t)
    (hderiv : ∀ t, 0 < t → g t ≤ f t → f' t ≤ g' t)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 l))
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 l)) :
    ∀ t, 0 < t → f t ≤ g t := by
  intro t ht
  have hlim : Tendsto (fun a => g t + max (f a - g a) 0) (𝓝[>] 0) (𝓝 (g t)) := by
    convert! tendsto_const_nhds.add ((hf0.sub hg0).max tendsto_const_nhds) using 1
    simp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  apply za
    (fun x hx => hf x (ha.1.trans_le hx.1))
    (fun x hx => hg x (ha.1.trans_le hx.1))
    (fun x hx => hderiv x (ha.1.trans_le hx.1))
    (le_max_right (f a - g a) 0)
  · have hgmax := le_max_left (f a - g a) 0
    linarith
  · exact ⟨ha.2.le, le_rfl⟩

def qK (s : ℝ) : ℝ := 1 / (s ^ 2 * Real.artanh s)

def comparisonV (u : ℝ) : ℝ :=
  2 * u * Real.artanh u * ∫ s in u..1, qK s

def qq (t : ℝ) : ℝ := comparisonV (Real.exp (-t))

theorem measurable_comparisonKernel : Measurable qK               := by
  unfold qK Real.artanh
  fun_prop

theorem zj                      {s : ℝ} (hs : 0 ≤ s) : 0 ≤ qK               s := by
  exact one_div_nonneg.mpr (mul_nonneg (sq_nonneg s) (Real.artanh_nonneg hs))

@[simp] theorem comparisonKernel_one : qK               1 = 0 := by
  norm_num [qK, Real.artanh]

theorem comparisonKernel_le {u s : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hus : u ≤ s) (hs1 : s ≤ 1) : qK               s ≤ qK               u := by
  by_cases hs : s = 1
  · subst s
    simpa using zj hu.le
  · have hslt : s < 1 := lt_of_le_of_ne hs1 hs
    apply one_div_le_one_div_of_le
      (mul_pos (sq_pos_of_pos hu) (Real.artanh_pos ⟨hu, hu1⟩))
    exact mul_le_mul (sq_le_sq₀ hu.le (hu.le.trans hus) |>.mpr hus)
      (Real.artanh_le_artanh (by linarith) hslt hus)
      (Real.artanh_nonneg hu.le) (sq_nonneg s)

theorem zI {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    IntervalIntegrable qK               volume u 1 := by
  apply (intervalIntegrable_const (c := qK u)).mono_fun'
    measurable_comparisonKernel.aestronglyMeasurable
  rw [uIoc_of_le hu1.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (zj (hu.le.trans hs.1.le))]
  exact comparisonKernel_le hu hu1 hs.1.le hs.2

theorem continuousAt_comparisonKernel {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    ContinuousAt qK               u := by
  exact continuousAt_const.div
    ((continuousAt_id.pow 2).mul (qh                ⟨by linarith, hu1⟩).continuousAt)
    (mul_ne_zero (pow_ne_zero 2 hu.ne') (ne_of_gt (Real.artanh_pos ⟨hu, hu1⟩)))

theorem comparisonV_nonneg {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ comparisonV u := by
  apply mul_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) hu) (Real.artanh_nonneg hu)
  · exact intervalIntegral.integral_nonneg hu1 fun s hs =>
      zj (hu.trans hs.1)

theorem comparisonV_le_endpoint_bound {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    comparisonV u ≤ 2 * (1 - u) / u := by
  have hI : (∫ s in u..1, qK               s) ≤ (1 - u) * qK               u := by
    calc
      _ ≤ ∫ _s in u..1, qK u :=
        intervalIntegral.integral_mono_on hu1.le (zI hu hu1)
          intervalIntegrable_const (fun s hs => comparisonKernel_le hu hu1 hs.1 hs.2)
      _ = _ := by simp
  unfold comparisonV
  calc
    _ ≤ 2 * u * Real.artanh u * ((1 - u) * qK u) :=
      mul_le_mul_of_nonneg_left hI
        (mul_nonneg (mul_nonneg (by norm_num) hu.le) (Real.artanh_nonneg hu.le))
    _ = 2 * (1 - u) / u := by
      unfold qK
      field_simp [hu.ne', (Real.artanh_pos ⟨hu, hu1⟩).ne']

theorem tendsto_comparisonVTime_zero :
    Tendsto qq              (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun t : ℝ => 2 * (1 - Real.exp (-t)) / Real.exp (-t))
      (𝓝[>] 0) (𝓝 0) := by
    convert! (tendsto_const_nhds.mul (tendsto_const_nhds.sub hu)).div hu (by norm_num) using 1
    norm_num
  apply squeeze_zero' _ _ hbound
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact comparisonV_nonneg (Real.exp_pos _).le (le_of_lt (Real.exp_lt_one_iff.mpr (by linarith)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact comparisonV_le_endpoint_bound (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))

theorem hasDerivAt_comparisonV {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt comparisonV
      (2 * (Real.artanh u + u / (1 - u ^ 2)) *
        (∫ s in u..1, qK               s) - 2 / u) u := by
  have hI := intervalIntegral.integral_hasDerivAt_left
    (zI hu hu1)
    measurable_comparisonKernel.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_comparisonKernel hu hu1)
  have hprod := (((hasDerivAt_id u).const_mul 2).mul
    (qh                ⟨by linarith, hu1⟩)).mul hI
  convert! hprod using 1
  simp only [id_eq, Pi.mul_apply]
  unfold qK
  field_simp [hu.ne', (Real.artanh_pos ⟨hu, hu1⟩).ne']
  ring

theorem hasDerivAt_comparisonVTime {t : ℝ} (ht : 0 < t) :
    let u := Real.exp (-t)
    HasDerivAt qq
      (2 - (1 + u / ((1 - u ^ 2) * Real.artanh u)) * qq              t) t := by
  dsimp only
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hderiv := (hasDerivAt_comparisonV hu hu1).comp t (hasDerivAt_id t).neg.exp
  convert! hderiv using 1
  simp only [id_eq, Pi.neg_apply]
  unfold qq comparisonV
  have hden : 1 - Real.exp (-t) ^ 2 ≠ 0 := by nlinarith
  field_simp [hu.ne', (Real.artanh_pos ⟨hu, hu1⟩).ne', hden]
  ring

private theorem sq_lt_one_of_mem {u : ℝ} (hu : u ∈ Ioo (-1) 1) : u ^ 2 < 1 := by
  have hp : 0 < (1 - u) * (u + 1) := mul_pos (by linarith [hu.2]) (by linarith [hu.1])
  nlinarith

private theorem hasDerivAt_artanh_cubic_gap {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt (fun x : ℝ => Real.artanh x - x - x ^ 3 / 3)
      (u ^ 4 / (1 - u ^ 2)) u := by
  have hden : 1 - u ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (sq_lt_one_of_mem hu))
  convert! ((qh hu).sub (hasDerivAt_id u)).sub
    (((hasDerivAt_id u).pow 3).div_const 3) using 1
  simp only [id_eq]
  field_simp [hden]
  ring

theorem artanh_cubic_lower {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    u + u ^ 3 / 3 ≤ Real.artanh u := by
  have hm : MonotoneOn (fun x : ℝ => Real.artanh x - x - x ^ 3 / 3) (Ico 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    · intro x hx
      exact (hasDerivAt_artanh_cubic_gap ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      exact (hasDerivAt_artanh_cubic_gap ⟨by linarith [hx'.1], hx'.2⟩).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
      exact div_nonneg (by positivity)
        (sub_nonneg.mpr (le_of_lt (sq_lt_one_of_mem ⟨by linarith [hx'.1], hx'.2⟩)))
  have h := hm (show (0 : ℝ) ∈ Ico 0 1 by norm_num) ⟨hu, hu1⟩ hu
  simp only [Real.artanh_zero, sub_zero] at h
  linarith

def zT (u : ℝ) : ℝ := u / (1 - u ^ 2 / 2) - Real.artanh u

theorem zM {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt zT
      (u ^ 2 * (2 - 3 * u ^ 2) / ((2 - u ^ 2) ^ 2 * (1 - u ^ 2))) u := by
  have hsq := sq_lt_one_of_mem hu
  have hden : 1 - u ^ 2 / 2 ≠ 0 := by nlinarith
  have hden' : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hden'' : 2 - u ^ 2 ≠ 0 := by nlinarith
  have hd := ((hasDerivAt_id u).div
    ((hasDerivAt_const u 1).sub (((hasDerivAt_id u).pow 2).div_const 2)) hden).sub
      (qh hu)
  convert! hd using 1
  simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
  field_simp [hden, hden', hden'']
  ring

theorem artanh_le_rational {u : ℝ} (hu : 0 ≤ u) (hu9 : u ≤ 9 / 10) :
    Real.artanh u ≤ u / (1 - u ^ 2 / 2) := by
  let c : ℝ := Real.sqrt (2 / 3)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc9 : c < 9 / 10 := by nlinarith
  have hdenpos : ∀ x ∈ Icc (0 : ℝ) (9 / 10),
      0 < (2 - x ^ 2) ^ 2 * (1 - x ^ 2) := by
    intro x hx
    have hsq : x ^ 2 < 1 := sq_lt_one_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hleft : MonotoneOn zT                (Icc 0 c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
    · intro x hx
      exact (zM                           ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) c := interior_subset hx
      exact (zM                           ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) c := interior_subset hx
      have hsq : x ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hx'.1 hc0).mpr hx'.2
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith))
        (hdenpos x ⟨hx'.1, hx'.2.trans hc9.le⟩).le
  have hright : AntitoneOn zT                (Icc c (9 / 10)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c (9 / 10))
    · intro x hx
      exact (zM                           ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Icc c (9 / 10 : ℝ) := interior_subset hx
      exact (zM                           ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Icc c (9 / 10 : ℝ) := interior_subset hx
      have hx0 : 0 ≤ x := hc0.trans hx'.1
      have hsq : c ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hc0 hx0).mpr hx'.1
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith))
        (hdenpos x ⟨hx0, hx'.2⟩).le
  have hend : 0 ≤ zT                (9 / 10) := by
    have ha : Real.artanh (9 / 10) = Real.log 19 / 2 := by
      rw [Real.artanh_eq_half_log (by norm_num)]
      norm_num
      ring
    unfold zT
    rw [ha]
    norm_num
    linarith [log_nineteen_lt_three]
  have hgap : 0 ≤ zT                u := by
    by_cases huc : u ≤ c
    · have h := hleft ⟨le_rfl, hc0⟩ ⟨hu, huc⟩ hu
      simpa [zT] using h
    · exact hend.trans (hright ⟨le_of_not_ge huc, hu9⟩ ⟨hc9.le, le_rfl⟩ hu9)
  exact sub_nonneg.mp hgap

def qa (s : ℝ) : ℝ := (1 - s ^ 2 / 2) / s ^ 3

def comparisonPrimitive (s : ℝ) : ℝ := -(1 / (2 * s ^ 2)) - Real.log s / 2

theorem comparisonModelKernel_le {s : ℝ} (hs : 0 < s) (hs9 : s ≤ 9 / 10) :
    qa                    s ≤ qK               s := by
  have hs1 : s < 1 := by linarith
  have hsq := sq_lt_one_of_mem (show s ∈ Ioo (-1) 1 from ⟨by linarith, hs1⟩)
  have hnum : 0 < 1 - s ^ 2 / 2 := by linarith
  have ha := (le_div_iff₀ hnum).mp (artanh_le_rational hs.le hs9)
  have hmul := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
  unfold qa qK
  apply (div_le_div_iff₀ (pow_pos hs 3)
    (mul_pos (sq_pos_of_pos hs) (Real.artanh_pos ⟨hs, hs1⟩))).mpr
  nlinarith

theorem hasDerivAt_comparisonPrimitive {s : ℝ} (hs : 0 < s) :
    HasDerivAt comparisonPrimitive (qa                    s) s := by
  have hden : 2 * s ^ 2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_const s 1).div
    (((hasDerivAt_id s).pow 2).const_mul 2) hden).neg).sub
      ((Real.hasDerivAt_log hs.ne').div_const 2)
  convert! hd using 1
  simp only [id_eq, Pi.pow_apply]
  unfold qa
  field_simp [hs.ne']
  ring

theorem continuousAt_comparisonModelKernel {s : ℝ} (hs : 0 < s) :
    ContinuousAt qa                    s := by
  unfold qa
  fun_prop (disch := positivity)

theorem integral_comparisonModelKernel {u : ℝ} (hu : 0 < u) (hu9 : u ≤ 9 / 10) :
    (∫ s in u..(9 / 10), qa s) =
      (1 - u ^ 2 * qd          u) / (2 * u ^ 2) := by
  have hpos : ∀ s ∈ uIcc u (9 / 10), 0 < s := by
    intro s hs
    rw [uIcc_of_le hu9] at hs
    exact hu.trans_le hs.1
  have hint : IntervalIntegrable qa volume u (9 / 10) :=
    ContinuousOn.intervalIntegrable
      (fun s hs => (continuousAt_comparisonModelKernel (hpos s hs)).continuousWithinAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_comparisonPrimitive (hpos s hs)) hint]
  unfold comparisonPrimitive qd
  norm_num
  field_simp [hu.ne']
  ring

theorem comparisonV_lower {u : ℝ} (hu : 0 < u) (hu9 : u ≤ 9 / 10) :
    Real.artanh u / u * (1 - u ^ 2 * qd          u) ≤ comparisonV u := by
  have hu1 : u < 1 := by linarith
  have hkernel := zI hu hu1
  have hkernel9 : IntervalIntegrable qK               volume u (9 / 10) := by
    apply hkernel.mono_set
    rw [uIcc_of_le hu9, uIcc_of_le hu1.le]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hmodel : IntervalIntegrable qa                    volume u (9 / 10) := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [uIcc_of_le hu9] at hs
    exact (continuousAt_comparisonModelKernel (hu.trans_le hs.1)).continuousWithinAt
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc u 1)] qK               := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact zj (hu.le.trans hs.1.le)
  have hI : (1 - u ^ 2 * qd u) / (2 * u ^ 2) ≤
      ∫ s in u..1, qK               s := by
    rw [← integral_comparisonModelKernel hu hu9]
    calc
      _ ≤ ∫ s in u..(9 / 10), qK s :=
        intervalIntegral.integral_mono_on hu9 hmodel hkernel9
          (fun s hs => comparisonModelKernel_le (hu.trans_le hs.1) hs.2)
      _ ≤ ∫ s in u..1, qK s :=
        intervalIntegral.integral_mono_interval le_rfl hu9 (by norm_num) hpos hkernel
  have hm := mul_le_mul_of_nonneg_left hI
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu.le)
      (Real.artanh_nonneg hu.le))
  convert! hm using 1
  field_simp [hu.ne']

theorem one_sub_comparisonV_le {u : ℝ} (hu0 : 1 / 5 ≤ u) (hu1 : u ≤ 5 / 8) :
    1 - comparisonV u ≤ 5 / 2 * u ^ 2 := by
  have hu : 0 < u := by linarith
  have hu9 : u ≤ 9 / 10 := by linarith
  have hcubic := artanh_cubic_lower hu.le (show u < 1 by linarith)
  have hratio : 1 + u ^ 2 / 3 ≤ Real.artanh u / u := by
    apply (le_div_iff₀ hu).mpr
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hratio
    (comparisonC_integral_bracket_nonneg hu hu9)
  have hlow := comparisonV_lower hu hu9
  have hQ := mul_le_mul_of_nonneg_left (comparisonC_middle_bound hu0 hu1) (sq_nonneg u)
  nlinarith

def zJ (m : ℝ) : ℝ := m ^ 2 * ell - psi m

theorem comparisonBias_eq (m : ℝ) :
    entropy m = (1 - m ^ 2) * ell + zJ             m := by
  unfold zJ entropy
  ring

theorem comparisonBias_bounds {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ zJ             m ∧ zJ             m ≤ m ^ 2 * (ell - 1 / 2) := by
  have hlow := half_sq_le_psi hm
  have hupp := psi_le_ell_mul_sq hm
  unfold zJ
  constructor <;> nlinarith

def qc (A B t : ℝ) : ℝ :=
  A * entropy (Real.exp (-t)) + B * qq t

theorem hasDerivAt_entropy_exp_neg {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => entropy (Real.exp (-z)))
      (Real.exp (-t) * Real.artanh (Real.exp (-t))) t := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  convert! (hasDerivAt_entropy ⟨by linarith, hu1⟩).comp t (hasDerivAt_id t).neg.exp using 1
  simp only [id_eq, Pi.neg_apply]
  ring

theorem hasDerivAt_comparisonLower (A B : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (qc A B)
      (A * r (psi (Real.exp (-t))) +
        B * (2 - rDeriv (psi (Real.exp (-t))) * qq              t)) t := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [r_psi ⟨by linarith, hu1⟩, rDeriv_psi ⟨hu, hu1⟩]
  exact
    ((hasDerivAt_entropy_exp_neg ht).const_mul A).add ((hasDerivAt_comparisonVTime ht).const_mul B)

theorem comparisonLower_pos {A B t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 < t) :
    0 < qc              A B t := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact add_pos_of_pos_of_nonneg
    (mul_pos hA (entropy_pos ⟨by linarith, hu1⟩))
    (mul_nonneg hB (comparisonV_nonneg hu.le hu1.le))

theorem tendsto_comparisonLower_zero (A B : ℝ) :
    Tendsto (qc              A B) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => entropy (Real.exp (-t))) (𝓝[>] 0) (𝓝 0) := by
    convert! (continuous_entropy.tendsto 1).comp hu using 1
    simp
  convert! (tendsto_const_nhds.mul hh).add
    (tendsto_const_nhds.mul tendsto_comparisonVTime_zero) using 1
  simp

theorem comparisonLower_subsolution
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    {A B H t : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hH : H = A * ell + B) (ht : 0 < t) :
    A * r (psi (Real.exp (-t))) +
        B * (2 - rDeriv (psi (Real.exp (-t))) * qq t) ≤
      2 * (H - qc              A B t) + A * L (qc              A B t / A) := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHu : 0 < entropy (Real.exp (-t)) := entropy_pos ⟨by linarith, hu1⟩
  have hlowpos := comparisonLower_pos hA hB ht
  have htangent := hLsupport _ hHu _ (div_pos hlowpos hA)
  have hscaled : A * L (entropy (Real.exp (-t))) +
      LDeriv (entropy (Real.exp (-t))) * (B * qq t) ≤
        A * L (qc              A B t / A) := by
    calc
      _ = A * (L (entropy (Real.exp (-t))) +
          LDeriv (entropy (Real.exp (-t))) *
            (qc              A B t / A - entropy (Real.exp (-t)))) := by
              unfold qc
              field_simp [hA.ne']
              ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htangent hA.le
  rw [L_entropy ⟨by linarith, hu1⟩, LDeriv_entropy ⟨hu, hu1⟩] at hscaled
  rw [hH]
  unfold qc entropy at hscaled ⊢
  nlinarith [hscaled]

theorem comparison_rhs_antitone (hLmono : AntitoneOn L (Ioi 0))
    {A : ℝ} (hA : 0 < A) (H : ℝ) :
    AntitoneOn (fun x => 2 * (H - x) + A * L (x / A)) (Ioi 0) := by
  intro x hx y hy hxy
  have hL := hLmono (div_pos hx hA) (div_pos hy hA) ((div_le_div_iff_of_pos_right hA).mpr hxy)
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hL hA.le)

theorem comparisonLower_le_of_differential_inequality
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    {A B H : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hH : H = A * ell + B)
    (h h' : ℝ → ℝ) (hpos : ∀ t, 0 < t → 0 < h t)
    (hderiv : ∀ t, 0 < t → HasDerivAt h (h' t) t)
    (hdiff : ∀ t, 0 < t → 2 * (H - h t) + A * L (h t / A) ≤ h' t)
    (hinit : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    ∀ t, 0 < t → qc              A B t ≤ h t := by
  apply le_of_deriv_le_on_above_of_tendsto
    (fun t ht => hasDerivAt_comparisonLower A B ht) hderiv
    _ (tendsto_comparisonLower_zero A B) hinit
  intro t ht horder
  exact (comparisonLower_subsolution hLsupport hA hB hH ht).trans
    (((comparison_rhs_antitone hLmono hA H) (hpos t ht)
      (comparisonLower_pos hA hB ht) horder).trans (hdiff t ht))

theorem hasDerivAt_psi_exp_neg {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => psi (Real.exp (-z)))
      (-r (psi (Real.exp (-t)))) t := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [r_psi ⟨by linarith, hu1⟩]
  convert! (hasDerivAt_psi ⟨by linarith, hu1⟩).comp t (hasDerivAt_id t).neg.exp using 1
  simp only [id_eq, Pi.neg_apply]
  ring

theorem small_information_comparison
    (hrmono : MonotoneOn r (Ico 0 ell))
    (S S' : ℝ → ℝ) {t0 : ℝ} (ht0 : 0 < t0)
    (hderiv : ∀ t, t0 ≤ t → HasDerivAt S (S' t) t)
    (hrange : ∀ t, t0 ≤ t → S t ∈ Ico 0 ell)
    (hdecay : ∀ t, t0 ≤ t → S' t ≤ -r (S t))
    (hstart : S t0 ≤ psi (Real.exp (-t0))) :
    ∀ t, t0 ≤ t → S t ≤ psi (Real.exp (-t)) := by
  intro t htt0
  refine le_of_deriv_le_on_above (a := t0) (b := t)
    (fun z hz => hderiv z hz.1)
    (fun z hz => hasDerivAt_psi_exp_neg (ht0.trans_le hz.1))
    ?_ hstart t ⟨htt0, le_rfl⟩
  intro z hz hcross
  have hz0 : 0 < z := ht0.trans_le hz.1
  have hu := Real.exp_pos (-z)
  have hu1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpsi : psi (Real.exp (-z)) ∈ Ico 0 ell :=
    ⟨psi_nonneg _, psi_lt_ell ⟨by linarith, hu1⟩⟩
  exact (hdecay z hz.1).trans (neg_le_neg (hrmono hpsi (hrange z hz.1) hcross))

theorem noiseFlow_comparison_lower_from_dissipation
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) :
    ∀ t, 0 < t →
      qc (1 - (cubeAverage F) ^ 2) (zJ (cubeAverage F)) t ≤
        qD             (qP        F t) := by
  have hm : |cubeAverage F| ≤ 1 :=
    (abs_lt.mpr (qf hF hnc)).le
  have hA : 0 < 1 - (cubeAverage F) ^ 2 :=
    meanVariance_pos_of_signValued_nonconstant hF hnc
  apply comparisonLower_le_of_differential_inequality hLmono hLsupport hA
    (comparisonBias_bounds hm).1 (comparisonBias_eq (cubeAverage F))
    (fun t => qD (qP F t)) (fun t => qO (qP F t))
    (fun t ht => entropyAverage_noiseFlow_pos F hF hnc ht)
    (fun t ht => hasDerivAt_entropyAverage_noiseFlow F hF hnc ht)
    _ (tendsto_entropyAverage_noiseFlow_zero_right F hF)
  intro t ht
  simpa only [qA, qF, cubeAverage_noiseFlow] using
    hmonoD (qP F t) (qw F hF hnc ht) (isIncreasing_noiseFlow F hinc ht.le)

theorem informationDeficit_noiseFlow_le_comparison_from_dissipation
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) {t : ℝ} (ht : 0 < t) :
    qA (qP F t) ≤
      (1 - (cubeAverage F) ^ 2) * psi (Real.exp (-t)) +
        zJ             (cubeAverage F) * (1 - qq              t) := by
  have hlow := noiseFlow_comparison_lower_from_dissipation
    hLmono hLsupport hmonoD F hF hinc hnc t ht
  calc
    qA (qP F t) =
        entropy (cubeAverage F) - qD             (qP        F t) := by
      simp only [qA, cubeAverage_noiseFlow]
    _ ≤ entropy (cubeAverage F) -
        qc (1 - (cubeAverage F) ^ 2) (zJ (cubeAverage F)) t :=
      sub_le_sub_left hlow _
    _ = _ := by
      rw [comparisonBias_eq (cubeAverage F)]
      unfold qc entropy
      ring

theorem informationDeficit_noiseFlow_le_psi_large_from_dissipation
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) {t : ℝ} (ht : 0 < t)
    (hu0 : 1 / 5 ≤ Real.exp (-t)) :
    qA                 (qP        F t) ≤ psi (Real.exp (-t)) := by
  have hu := Real.exp_pos (-t)
  have hu1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm : |cubeAverage F| ≤ 1 :=
    (abs_lt.mpr (qf hF hnc)).le
  have hB := comparisonBias_bounds hm
  have hP := half_sq_le_psi (show |Real.exp (-t)| ≤ 1 by rw [abs_of_pos hu]; exact hu1.le)
  have hS := informationDeficit_noiseFlow_le_comparison_from_dissipation
    hLmono hLsupport hmonoD F hF hinc hnc ht
  by_cases hlarge : 5 / 8 ≤ Real.exp (-t)
  · exact comparison_large_regime (cubeAverage F) (Real.exp (-t))
      (zJ (cubeAverage F)) (psi (Real.exp (-t)))
      (qA (qP F t)) (qq t)
      hB.1 hB.2 hP hS hlarge (comparisonV_nonneg hu.le hu1.le)
  · apply comparison_middle_regime (cubeAverage F) (Real.exp (-t))
      (zJ (cubeAverage F)) (psi (Real.exp (-t)))
      (qA (qP F t)) (qq t)
      hB.1 hB.2 hP hS
    exact one_sub_comparisonV_le hu0 (le_of_not_ge hlarge)

theorem dissipation_nonneg {n : ℕ} (g : Cube n → ℝ) (hg : qI g) :
    0 ≤ qO          g := by
  induction n with
  | zero => simp [qO]
  | succ n ih =>
      rw [dissipation_split]
      exact add_nonneg
        (div_nonneg (add_nonneg (ih _ (hg.restrict true)) (ih _ (hg.restrict false)))
          (by norm_num))
        (cubeAverage_nonneg fun x => pairDissipation_nonneg _ _ (hg.pairDomain x))

theorem antitone_informationDeficit_noiseFlow {n : ℕ}
    (F : Cube n → ℝ) (hF : qJ F) (hnc : ∃ x y, F x ≠ F y) :
    AntitoneOn (fun t => qA                 (qP        F t)) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (continuous_informationDeficit_noiseFlow F).continuousOn
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    exact (zb F hF hnc ht').hasDerivWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    exact neg_nonpos.mpr (dissipation_nonneg _ (qw F hF hnc ht'))

private theorem exp_neg_log_five : Real.exp (-Real.log 5) = (1 / 5 : ℝ) := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem informationDeficit_noiseFlow_le_psi_from_dissipation
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    (hrmono : MonotoneOn r (Ico 0 ell))
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (hsmallD : ∀ g : Cube n → ℝ, qI g → qA g ≤ s0 →
      r (qA g) ≤ qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) {t : ℝ} (ht : 0 < t) :
    qA                 (qP        F t) ≤ psi (Real.exp (-t)) := by
  have hlarge (z : ℝ) (hz : 0 < z) (huz : 1 / 5 ≤ Real.exp (-z)) :
      qA (qP F z) ≤ psi (Real.exp (-z)) :=
    informationDeficit_noiseFlow_le_psi_large_from_dissipation
      hLmono hLsupport hmonoD F hF hinc hnc hz huz
  by_cases hu0 : 1 / 5 ≤ Real.exp (-t)
  · exact hlarge t ht hu0
  · have ht0 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hstart : qA (qP F (Real.log 5)) ≤ psi (Real.exp (-Real.log 5)) :=
      hlarge (Real.log 5) ht0 (by rw [exp_neg_log_five])
    have hstart0 : qA                 (qP        F (Real.log 5)) ≤ s0 := by
      simpa only [exp_neg_log_five, s0] using hstart
    have hSsmall : ∀ z, Real.log 5 ≤ z → qA                 (qP        F z) ≤ s0 := by
      intro z hz
      exact ((antitone_informationDeficit_noiseFlow F hF hnc) ht0 (ht0.trans_le hz) hz).trans hstart0
    have hSrange : ∀ z, Real.log 5 ≤ z → qA                 (qP        F z) ∈ Ico 0 ell := by
      intro z hz
      refine ⟨qj (qw F hF hnc (ht0.trans_le hz)), ?_⟩
      exact (hSsmall z hz).trans_lt (psi_lt_ell (by norm_num : (1 / 5 : ℝ) ∈ Ioo (-1) 1))
    have hbound := small_information_comparison hrmono
      (fun z => qA (qP F z)) (fun z => -qO (qP F z)) ht0
      (fun z hz => zb F hF hnc (ht0.trans_le hz))
      hSrange
      (fun z hz => neg_le_neg (hsmallD _ (qw F hF hnc (ht0.trans_le hz))
        (hSsmall z hz))) hstart
    apply hbound t
    have hcomp : Real.exp (-t) ≤ Real.exp (-Real.log 5) := by
      rw [exp_neg_log_five]
      exact le_of_not_ge hu0
    have hcomp' := Real.exp_le_exp.mp hcomp
    linarith

theorem informationDeficit_noise_le_psi_from_dissipation
    (hLmono : AntitoneOn L (Ioi 0))
    (hLsupport : ∀ x, 0 < x → ∀ y, 0 < y → L x + LDeriv x * (y - x) ≤ L y)
    (hrmono : MonotoneOn r (Ico 0 ell))
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (hsmallD : ∀ g : Cube n → ℝ, qI g → qA g ≤ s0 →
      r (qA g) ≤ qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    qA                 (qB            u F) ≤ psi u := by
  have ht : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu0 hu1)
  simpa only [qP, neg_neg, Real.exp_log hu0] using
    informationDeficit_noiseFlow_le_psi_from_dissipation hLmono hLsupport hrmono hmonoD hsmallD
      F hF hinc hnc ht

theorem informationDeficit_noise_le_psi_from_sharp_dissipation
    {n : ℕ}
    (hmonoD : ∀ g : Cube n → ℝ, qI g → qR g →
      2 * qA g + qF g * L (qD g / qF g) ≤
        qO g)
    (hsmallD : ∀ g : Cube n → ℝ, qI g → qA g ≤ s0 →
      r (qA g) ≤ qO g)
    (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    qA                 (qB            u F) ≤ psi u := by
  have hrmono : MonotoneOn r (Ico 0 ell) := by
    intro x hx y hy hxy
    have hgap := monotoneOn_rGap hx hy hxy
    unfold rGap at hgap
    linarith
  exact informationDeficit_noise_le_psi_from_dissipation
    antitoneOn_L L_support hrmono hmonoD hsmallD F hF hinc hnc u hu0 hu1

theorem informationDeficit_noise_le_psi_of_increasing
    {n : ℕ} (F : Cube n → ℝ) (hF : qJ F) (hinc : qR F)
    (hnc : ∃ x y, F x ≠ F y) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    qA (qB u F) ≤ psi u :=
  informationDeficit_noise_le_psi_from_sharp_dissipation
    (fun g hg hmono => monotone_dissipation g hg hmono)
    (fun g hg hS => small_information_dissipation g hg hS)
    F hF hinc hnc u hu0 hu1

end LeanBlast.CourtadeKumar

end

end OAI

end

-- OAI.InformationTheory.BooleanNoise.Main
section

namespace OAI

noncomputable section

namespace LeanBlast.CourtadeKumar

theorem informationDeficit_noise_le_psi_of_increasing_case {n : ℕ}
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hcase : 0 < u → u < 1 →
      ∀ G : Cube n → ℝ, qJ G → qR G →
        (∃ x y, G x ≠ G y) →
          qA (qB u G) ≤ psi u)
    (F : Cube n → ℝ) (hF : qJ F) :
    qA                 (qB            u F) ≤ psi u := by
  classical
  by_cases hu0 : u = 0
  · subst u
    simp
  by_cases hu1 : u = 1
  · subst u
    exact informationDeficit_noise_one_le F hF
  have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hult : u < 1 := lt_of_le_of_ne hu.2 hu1
  obtain ⟨G, hG, hinc, _, hdom⟩ := exists_increasing_informationDeficit_ge u hu F hF
  apply hdom.trans
  by_cases hnc : ∃ x y, G x ≠ G y
  · exact hcase hupos hult G hG hinc hnc
  · have hconstant : G = fun _ => G (fun _ => false) := by
      funext x
      by_contra hx
      exact hnc ⟨x, (fun _ => false), hx⟩
    rw [hconstant, informationDeficit_noise_const]
    exact psi_nonneg u

theorem informationDeficit_noise_le_psi {n : ℕ}
    (F : Cube n → ℝ) (hF : qJ F)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    qA                 (qB            u F) ≤ psi u := by
  apply informationDeficit_noise_le_psi_of_increasing_case u hu _ F hF
  intro hu0 hu1 G hG hinc hnc
  exact informationDeficit_noise_le_psi_of_increasing G hG hinc hnc u hu0 hu1

theorem courtadeKumar_bound {n : ℕ} (ε : ℝ)
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ (1 : ℝ) / 2) (f : Cube n → Bool) :
    mutualInformation ε f ≤ 1 - binaryEntropy            ε := by
  rw [mutualInformation_eq_informationDeficit ε f hε0 hεhalf,
    one_sub_binaryEntropy_eq_psi]
  apply div_le_div_of_nonneg_right _ ell_pos.le
  apply informationDeficit_noise_le_psi (qt f) (isSignValued_signEncoding f)
  constructor <;> linarith

end LeanBlast.CourtadeKumar

end

end OAI

end

namespace OMA.CourtadeKumarBridge

open OMA.S_itp_courtade_kumar
open scoped BigOperators

theorem mutualInformation_as_entropy {n : ℕ} (p : ℝ) (hp : 0 < p)
    (hp' : p < (1 : ℝ) / 2) (f : Cube n → Bool) :
    mutualInformation p f =
      ((∑ b : Bool, Real.negMulLog (functionMarginal p f b)) +
        (∑ y : Cube n, Real.negMulLog (observationMarginal p f y)) -
        (∑ z : Bool × Cube n, Real.negMulLog (jointProbability               p f z.1 z.2))) / ell := by
  let J := jointProbability p f
  let A := functionMarginal p f
  let B := observationMarginal p f
  have hJ (b : Bool) (y : Cube n) : 0 ≤ J b y := by
    have hq : 0 ≤ 1 - p := by linarith
    change 0 ≤ jointProbability p f b y
    unfold jointProbability cubeAverage
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro x _
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · exact hq
      · exact hp.le
    · exact le_rfl
  have hterm (b : Bool) (y : Cube n) :
      (if 0 < J b y then J b y * Real.log (J b y / (A b * B y)) else 0) =
        J b y * Real.log (J b y) -
          (J b y * Real.log (A b) + J b y * Real.log (B y)) := by
    by_cases h : 0 < J b y
    · have hA : 0 < A b := by
        change 0 < ∑ t, J b t
        exact h.trans_le (Finset.single_le_sum (fun t _ => hJ b t) (Finset.mem_univ y))
      have hB : 0 < B y := by
        change 0 < ∑ t, J t y
        exact h.trans_le (Finset.single_le_sum (fun t _ => hJ t y) (Finset.mem_univ b))
      rw [if_pos h, Real.log_div h.ne' (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne']
      ring
    · have hz : J b y = 0 := le_antisymm (le_of_not_gt h) (hJ b y)
      simp [hz]
  have sumA :
      (∑ b, ∑ y, J b y * Real.log (A b)) = ∑ b, A b * Real.log (A b) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul]
    rfl
  have sumB :
      (∑ b, ∑ y, J b y * Real.log (B y)) = ∑ y, B y * Real.log (B y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    rfl
  change (∑ b, ∑ y, if 0 < J b y then J b y * Real.log (J b y / (A b * B y)) else 0) / ell =
    ((∑ b, Real.negMulLog (A b)) + (∑ y, Real.negMulLog (B y)) -
        (∑ z : Bool × Cube n, Real.negMulLog (J z.1 z.2))) / ell
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sumA, sumB, Fintype.sum_prod_type]
  simp_rw [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

end OMA.CourtadeKumarBridge

theorem OMA.solution : OMA.R_itp_courtade_kumar_R1.H1 := by
  intro n p hp hp' f
  rw [← OMA.CourtadeKumarBridge.mutualInformation_as_entropy p hp hp' f]
  exact OAI.LeanBlast.CourtadeKumar.courtadeKumar_bound p hp.le hp'.le f
