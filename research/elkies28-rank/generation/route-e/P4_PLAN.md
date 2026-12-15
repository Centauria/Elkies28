# P4：真实整数生成性 `Function.Surjective ordinaryPi`

状态：2026-12-15 10:10，lead 独立数学审核通过（见 §1），开始 Lean 实现。
本文件是 P4 的接口契约与任务边界；任何模块若偏离下列定理签名，需先通知 lead 与其他 agent。

## 0. 目标

证明（无条件，依赖 OAI ERH、E2 通用解析链、E3 全量覆盖）：

```lean
theorem Elkies28.RouteE.surjective_ordinaryPi_routeE :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

其中 `ordinaryPi : (Fin 92638 → ℤ) →ₗ[ℤ] Additive (ClassGroup (𝓞 K28Cubic.K))`，
`ordinaryClass j := Additive.ofMul (ordinaryPrime j).classGroupMk`。
`ordinaryPi` 满射 ⇔ `Subgroup.closure (Set.range (fun j => (ordinaryPrime j).classGroupMk)) = ⊤`。

**不改动** E0、E2、E3、E4 已验收文件（OAIERH、GenerationTheorem、DirichletBridge、ZeroSum*、Coverage、FinalRank 等）。只新增 RouteE 模块 + lakefile 注册。

## 1. 数学审核结论（d 次情形，保留原常数）

设 `κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ`，`κ ≠ 1`，`d := Nat.card κ.range ≥ 2`，
`U := classQuadraticU κ = ⟨ker ξ, _⟩`，`H := classQuadraticH κ = fixedFieldOf U`。已知（现有代码已验证，需推广到一般 d）：

- `[H:K] = d`（`finrank K H = d`），`finrank ℚ H = 3d`；
- `H` 全实；每个有限素位置 `H/K` 非分歧；`differentIdeal (𝓞 K) (𝓞 H) = ⊤`；
- `|D_H| = |D_K|^d`，`fieldLogDiscriminant H = d * k28LogDiscriminant`；
- 对 `v : FinPlace K`，`v` 在 `H` 中完全分裂 ⇔ `κ (v.classGroupMk) = 1`
  （用 `galoisQZOfClassCharacter` 在 Frob 上的值 `ξ(φ) = (κ v.classGroupMk)⁻¹` + `U = ker ξ`）。

### 1.1 解析函数（σ > 1）

```
X = ξ_K'/ξ_K  =  L_K/2 + 3 g + P0 - q_K
Z = ξ_H'/ξ_H  =  d L_K/2 + 3 d g + P0 - q_H
Y = (Z - X)/(d-1) = L_K/2 + 3 g + (q_K - q_H)/(d-1)
S = X + Y = ((d-2) X + Z)/(d-1) = L_K + 6 g + P0 - qS
qS := ((d-2) q_K + q_H)/(d-1) = q_K + (q_H - q_K)/(d-1)
```

`S` 对任意 `d` 的 Γ 系数仍为 6，因 `Y` 中 Γ 部分相消。

```
P0 - X + Y = (d q_K - q_H)/(d-1) =: qR
           = q_K - (q_H - q_K)/(d-1) = qS - 2(q_H - q_K)/(d-1)
```

**关键更正**（相对任务原文 `q* = ((d-2)q_K+q_H)/(d-1)`）：`qS ≠ qR`（一般 d≥2）。两条恒等式各自正确，但用途不同：
- **qS** 用于 `S` 的常数界与三点不等式；
- **qR** 是 PL 分子 `P0 - X + Y ≡ qR` 对应的 Dirichlet 级数，其系数在 `n < T` 消失，用于指数衰减尾界。

### 1.2 各步正确性

1. **因子分解**：`G := Gal(Ω/K) ⧸ U`（有限交换，`|G| = d`）。
   `L := ∏_{ψ ∈ G^*, ψ ≠ 1} QZChar.artinHeckeL (pullbackQZChar U ψ)` 整函数。
   由 `dedekindZeta_eq_mul_prod_artinHeckeL`（在 Re>1）+ `P_series` 得
   `P H s = P K s * L s`（1 < s.re）。`EntireQuotient` 给出 `completedXi H = completedXi K * B`，`B := entireQuotient K H L` 整函数。
2. **射线特征**：对每个 `ψ ≠ 1`，`New.QZChar.exists_rayClassChar (pullback ψ)` 给出
   `χ_ψ : RayClassCharacter K m_ψ`，满足 `m_ψ = ⊤`（因 `inertiaGroup ≤ U ≤ ker (pullback ψ)`）、`χ_ψ` 非 principal、
   `∀ I, ‖χ_ψ I‖ ≤ 1`、`artinHeckeL (pullback ψ) = entireRayHeckeL K χ_ψ`（定义即 rfl）。
   若 `κ (v.classGroupMk) = 1`，取 Frob `φ`，则 `ξ(φ) = 1` 即 `φ ∈ U`，故 `χ_ψ v.asIdeal = ψ(mk φ) = 1`。
   于是 `vonMangoldtRay_eq_vonMangoldtK_of_small`（`K28BDFPrimePower.lean:27`，一般情形已有）给出
   `n < T → vonMangoldtRay K χ_ψ n = vonMangoldtK K n`。
3. **Dirichlet 系数**：`fieldQ H σ = fieldQ K σ + Σ_{ψ≠1} dirichletQ (rayReCoeff ψ) σ`，
   其中 `rayReCoeff ψ n := (vonMangoldtRay K χ_ψ n).re`。**不需要 hreal**：用复 `hasSum` 取实部（每项实部收敛绝对）。
   - `qS = q_K + (1/(d-1)) Σ_ψ q_ψ`，每项非负，且 `q_ψ ≤ q_K ≤ 3 qℚ`，故 `qS(3/2) ≤ 6 qℚ(3/2)`、`qS ≥ 0`。
   - `qR = q_K - (1/(d-1)) Σ_ψ q_ψ`，系数 `r n := vonMangoldtK K n - (1/(d-1)) Σ_ψ (vonMangoldtRay K χ_ψ n).re`。
     若所有 `Nv < T` 的 v 都满足 `κ(v.classGroupMk) = 1`，则每项相等，故 `r n = 0`（`n < T`）。
     又 `|(vonMangoldtRay K χ n).re| ≤ vonMangoldtK K n`，故 `|r n| ≤ 2 vonMangoldtK K n`（因 `1 + (d-1)/(d-1) = 2`）。
     由 `abs_dirichletQ_le_shift`：`|dirichletQ r σ| ≤ 6 qℚ(2) T^(2-σ)`（`σ ≥ 2`）。
4. **正实部**：
   - `Re X ≥ 0`：`xiLogDeriv_re_nonneg_of_ERH`（已有）。
   - `Re Y ≥ 0`：`xiLogDeriv_sub_re_nonneg_of_P_of_ERH'`（已有，输入 `hP`、`hgamma`、整函数 `B`），不需要 `B ≠ 0`。
   - `Re S = Re X + Re Y ≥ 0` 由 `sum_eq`；同时 `threePoint` 用
     `S_R = ((d-2) X_R + Z_R)/(d-1)`（`X_R, Z_R` 为零点截断和，系数 `m_K`、`m_H` 非负组合），
     `threePoint_zero_gap` 逐项成立，极限即得。
5. **显式常数**：`S(11/10) < L_K + 5`（仅需 `qS(11/10) ≥ 0`）；`S(3/2) ≥ L_K - 40/3`（仅需 `qS(3/2) ≤ 6 qℚ(3/2)` 与 `0 ≤ P0(3/2)+g(3/2)-qℚ(3/2)`）；`L_K < 317`；有理数算术给 `S(1) < 350`。
   全部复用 `GenerationTheorem.lean` 的 `S_eleven_tenths_lt`、`S_three_halves_lower`、`GenerationAnalyticInput.S_one_lt_350`、`sqrt_lt_708`，**常数 175/350/708/501264 不变**。
6. **PL**：`Q(s) = (1 - B(s)^2 - B(s)(X(s)-Y(s)))/((175+X(s))(175+Y(s)))`。
   `P0 - X + Y = qR` ⇒ `Q(s) = B(s) qR(s)/((175+X)(175+Y))`（`1 < s.re`），故 `|Q(σ)| ≤ |qR(σ)|/175² ≤ 6 qℚ(2) T^{2-σ}/175²`；`pl_at_one_of_halfPlane` + `sqrt_lt_708` 给 `sqrt T < 708`，`T=501264` 矛盾。
7. **对偶 → 整数生成**：
   `¬ Surjective ordinaryPi` ⇒ `B₀ := Subgroup.closure (range (fun j => (ordinaryPrime j).classGroupMk)) ≠ ⊤`。
   商群 `C ⧸ B₀` 非平凡有限交换；`card_hom_mulQZ` 给出非单位特征 `ψ`；`κ := ψ.comp (QuotientGroup.mk' B₀)` 满足 `κ ≠ 1` 且在全部 `ordinaryPrime j` 上为 1。
   同态 `ψ ∘ mk'` 自动是类群特征（无需模 2 结构）。
8. **E3 覆盖 → 小素理想全部消去**：
   `allSmallPrimeCover`（对所有 `Nv < 501264` 一次素理想）给出 `ordinaryClass j = Additive.ofMul (v.classGroupMk)`，即 `κ(v.classGroupMk) = 1`。
   再由 `K28CubicCoverage.smallPrimeClasses_subset_closure_primeNorm`（degree-2 类是 degree-1 类的逆，degree-3 类平凡）得：所有 `Nv < 501264` 的素理想类均被 κ 消去，即 `hsmall`。
   结合 `hsmall` 与 §1.2 得 `False`；故 `ordinaryPi` 满射。

结论：方案成立，且比二次版所需假设更弱（无需 hreal，无需 m_K ≤ m_H，无需 `B ≠ 0`）。

## 2. 模块与接口契约（lakefile 由 lead 注册）

所有模块 namespace `Elkies28.RouteE`（除非注明），文件位于 `proof/RouteE/`。
`#print sig` + `K28Audit.AxiomCheck.assert_axioms_only` 每个公开定理；不得 sorry/admit/native_decide/新增 axiom。
编译方式：`lake env lean -o` 单文件（≤2 线程）；不要启动全仓库或 NonScalar 构建；不改已有已验收文件。

### 2.1 `CharacterField.lean`（owner: quadratic-audit）

依赖：`K28Backward`、`K28QuadraticDegree`、`K28QuadraticFrobenius`、`K28QuadraticFactorization`、`K28QuadraticInfinity`、`RouteE.QuadraticDiscriminant`、`RouteE.EntireQuotient`、`RouteE.DirichletBridge`、`K28BDFPrimePower`、Mathlib `NumberField/Discriminant/Different.lean`。

必须导出（名字可微调但须在消息中统一）：
- `classCharacterDegree (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) : ℕ`（`Nat.card κ.range`）
- `classCharacterDegree_ge_two (hκ : κ ≠ 1) : 2 ≤ classCharacterDegree κ`
- `finrank_classQuadraticH_eq : Module.finrank K28Cubic.K (K28Backward.classQuadraticH κ) = classCharacterDegree κ`
- `finrank_rat_classQuadraticH : Module.finrank ℚ (K28Backward.classQuadraticH κ) = 3 * classCharacterDegree κ`
- `natAbs_discr_classQuadraticH_pow : (NumberField.discr (K28Backward.classQuadraticH κ)).natAbs = (NumberField.discr K28Cubic.K).natAbs ^ classCharacterDegree κ`
- `fieldLogDiscriminant_classQuadraticH : fieldLogDiscriminant (K28Backward.classQuadraticH κ) = (classCharacterDegree κ : ℝ) * k28LogDiscriminant`
- `classCharNontrivial (κ) : Finset (Gal(New.Ω/K28Cubic.K) ⧸ (K28Backward.classQuadraticU κ).toSubgroup →* Multiplicative New.QZ)`（非单位特征集）
- `classCharacterL (κ) : ℂ → ℂ := fun s => ∏ ψ ∈ classCharNontrivial κ, New.QZChar.artinHeckeL (New.pullbackQZChar (K28Backward.classQuadraticU κ) ψ) s`
- `differentiable_classCharacterL (κ) : Differentiable ℂ (classCharacterL κ)`
- `classCharacter_P_factorization (κ) : ∀ s, 1 < s.re → ElkiesAnalyticInterface.P (K28Backward.classQuadraticH κ) s = ElkiesAnalyticInterface.P K28Cubic.K s * classCharacterL κ s`
- 射线字典：`classCharRayMod κ ψ : Ideal (𝓞 K28Cubic.K)`、`classCharRayMod_eq_top`、`classCharRay κ ψ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K (classCharRayMod κ ψ)`、`classCharRay_nonprincipal`、`norm_classCharRay_le_one`、`artinHeckeL_pullback_eq_entireRayHeckeL`（rfl 或 simp）、
  `classCharRay_apply_of_kappa_eq_one {κ ψ} (hψ : ψ ≠ 1) {v} (hκv : κ v.classGroupMk = 1) : classCharRay κ ψ v.asIdeal = 1`、
  `classCharRay_vonMangoldt_eq_of_small {T} (hsmall : ∀ v, v.asIdeal.absNorm < T → κ v.classGroupMk = 1) {n} (hn : n < T) (ψ) : New.vonMangoldtRay K28Cubic.K (classCharRay κ ψ) n = (New.vonMangoldtK K28Cubic.K n : ℂ)`。
- 验证：`κ^d = 1` 等若需要只需 `galoisQZOfClassCharacter` 的 ker 指数；不要展开无用结论。

### 2.2 `CharacterSeries.lean`（owner: math-audit）

依赖：`DirichletBridge`、`EntireQuotient`、`GenerationTheorem`、`AbelianDedekindZeta`。
目标：通用的 hreal-free 射线级数与乘积因子分解工具（不依赖具体 κ）。
- `hasSum_dirichletTerm_ray_real` / `summable_dirichletTerm_ray_real`：对任意 `RayClassCharacter K χ`（`χ ≠ 1`、`∀I, ‖χ I‖ ≤ 1`、`σ > 1`），`Summable (dirichletTerm (fun n => (vonMangoldtRay K χ n).re) σ)` 且其 `tsum` 等于 `(-logDeriv (entireRayHeckeL K χ) (σ:ℂ)).re` 的实数形式（`(∑' n, ... : ℝ)` 与 `Complex.re` 关系）。
- `fieldQ_eq_add_rayRealQ_of_factorization_prod`：
  ```
  {ι : Type} [Fintype ι] (L : ι → ℂ → ℂ) (χ : ι → ...)
  (hL : ∀ i, Differentiable ℂ (L i)) (hfac : ∀ i, ∀ s, 1 < s.re → entireRayHeckeL K (χ i) s = L i s)
  (hfactor : ∀ s, 1 < s.re → dedekindP H s = dedekindP K s * ∏ i, L i s)
  {σ} (1 < σ) : fieldQ H σ = fieldQ K σ + ∑ i, dirichletQ (fun n => (vonMangoldtRay K (χ i) n).re) σ
  ```
- `combinedCoeff`、`dirichletQ_combinedCoeff`、`abs_combinedCoeff_le`、`combinedCoeff_zero_of_lt`、`abs_dirichletQ_combinedCoeff_le_shift`（给出 `C = 2`、`A = 6 * rationalQ` 形式，匹配 `GenerationTheorem.abs_dirichletQ_le_shift` 的参数）、以及 `combinedCoeff_eq` 对 `qR`。
- 建议接口参数统一成 `{K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]`，便于后续实例化。

### 2.3 `CharacterAnalytic.lean`（owner: pl-audit）

依赖：`CharacterField`、`CharacterSeries`、`ZeroPositivity`、`ZeroSumLimit`、`GenerationTheorem`、`ExplicitConstants`、`ThreePointConcavity`、`DirichletBridge`、`EntireQuotient`、`ERHCompletedBridge`（不导入 OAIERH，ERH 作为假设）。
必须导出（对任意 `κ ≠ 1`）：
- `classCharacterQStarS κ σ := (((classCharacterDegree κ : ℝ) - 2) * fieldQ K28Cubic.K σ + fieldQ (classQuadraticH κ) σ) / ((classCharacterDegree κ : ℝ) - 1)`
- `classCharacterQStarR κ σ := ((classCharacterDegree κ : ℝ) * fieldQ K28Cubic.K σ - fieldQ (classQuadraticH κ) σ) / ((classCharacterDegree κ : ℝ) - 1)`
- `threePoint_classCharacter`：`classCharacterS κ 1 ≤ (45/32)*classCharacterS κ (11/10) - (11/32)*classCharacterS κ (3/2)`，其中 `classCharacterS κ σ := (((d:ℝ)-2)*xiLogDerivReal K σ + xiLogDerivReal H σ)/((d:ℝ)-1)`，假设 `CompletedXiERH K`、`CompletedXiERH H`。
- `classCharGenerationAnalyticInput (κ) (hκ) (hERHK) (hERHH) (hERHQ) : GenerationAnalyticInput 501264 k28LogDiscriminant (classCharacterQStarS κ) rationalQ`
  （内部：`X := xiLogDerivReal K 1`；`Y := (xiLogDerivReal H 1 - xiLogDerivReal K 1)/(d-1)`；`S_one := classCharacterS κ 1`；`qS` 非负/≤6qℚ；`threePoint`；`pl_at_one` 用 `pl_at_one_of_halfPlane` 和 `qR` 尾界）。
- `no_classCharacterObstruction_501264 (κ) (hκ) (hsmall : ∀ v : FinPlace K28Cubic.K, v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1) (hERHK) (hERHH) (hERHQ) : False`
- 若需要，独立中间引理：`classCharacterY_nonneg`、`classCharacter_threePoint_S`、`classCharacter_pl_at_one`。
- 所有 ERH 用法仅 `CompletedXiERH K/H` + `CompletedXiERH ℚ`。

### 2.4 `IntegralGeneration.lean`（owner: coverage-audit）

依赖：`CharacterAnalytic`、`OAIERH`、`Coverage.AllSmallPrimes`、`K28CubicCoverage`、`BDFAdapter`、`K28OrdinaryPresentation`、`K28OrdinarySemanticCompat`、`K28Audit.AxiomCheck`、`TotalRealK28`、`K28QuadraticFactorization`、`ERHCompletedBridge`（或直接从 OAIERH 取 `completedXiERH_classQuadraticH_of_oai`）。
必须导出：
- `exists_classChar_of_not_surjective_ordinaryPi (h : ¬ Function.Surjective K28OrdinaryPresentation.ordinaryPi) : ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ, κ ≠ 1 ∧ ∀ j : Fin 92638, κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1`
- `surjective_ordinaryPi_of_forall_classChar (h : ∀ κ, κ ≠ 1 → (∀ j, κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1) → False) : Function.Surjective K28OrdinaryPresentation.ordinaryPi`
- `hsmall_of_allSmallPrimeCover {κ} (hκ : ∀ j, κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1) : ∀ v : FinPlace K28Cubic.K, v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1`
  （注意 `HeightOneSpectrum` vs `FinPlace` 名称；`ordinaryClassOfPrime` 处用 `ordinaryPrime j` 的 `classGroupMk`；`allSmallPrimeCover` 给 `v : HeightOneSpectrum (𝓞 K)`；`FinPlace K` 在非分歧/未分歧定义中的类型可能需 `v.toHeightOneSpectrum` 或直接对 `FinPlace` 使用 `allSmallPrimeCover v.toHeightOneSpectrum`；由 `K28BDFPrimePower` 的 `hχ : ∀ v : FinPlace K, ...` 类型确认）。
- `completedXiERH_classQuadraticH_of_oai (κ) : CompletedXiERH (K28Backward.classQuadraticH κ)`（通过 OAIERH 的 `entireERHWitness_of_oai` + `ERHCompletedBridge.CompletedXiERH_of_entireWitness`；利用 `isTotallyReal_classQuadraticH`）。
- `theorem surjective_ordinaryPi_routeE : Function.Surjective K28OrdinaryPresentation.ordinaryPi`
- `#print sig` + `assert_axioms_only` 所有公开定理。

### 2.5 独立审核（owner: route-audit）

产物 `research/elkies28-rank/generation/route-e/P4_AUDIT.md`：
- 逐式核验 §1.1–§1.2（尤其 `qS`/`qR` 区分、hreal-free 系数、三点非负组合、Y 正实部不需 `m_K≤m_H`、PL 尾界常数、对偶构造、E3→hsmall 的 degree-2/3 归约）；
- 检查实际 Lean 签名与假设是否与数学一致；报告任何缺口。

## 3. 协作规则

- 单文件编译 `lake env lean -o ...`（≤2 线程），不要运行 `lake build` 全量/NonScalar；不要修改其他模块。
- 模块间依赖：`CharacterAnalytic`/`IntegralGeneration` 可在 `CharacterField`/`CharacterSeries` olean 出现前先写独立/临时草稿，但最终编译按依赖顺序。
- 重要接口变更/阻塞立即发消息给 lead 及下游 owner；lead 负责 lakefile 注册、最终 `lake build`、审计与提交。
- 当前不要碰 B 的 `NonScalar` 构建；P4 的构建为单文件轻量任务，可与 line1 构建共存（但控制并发 ≤2 lean 进程/人，先看可用内存）。

## 4. 实现后更正与最终接口（2026-12-15 10:56）

数学审核（`P4_AUDIT.md`、`P4_AUDIT_XI.md`）确认方案对任意 `d = Nat.card κ.range ≥ 2` 成立、常数 175/350/708/501264 不变；实现中修正了本计划草案的以下表述（不影响最终定理）：

1. **`qS` 与 `qR` 必须区分**：
   - `qS := ((d-2) q_K + q_H)/(d-1) = q_K + (q_H - q_K)/(d-1)` 用于 `S = X + Y = L_K + 6g + P0 - qS` 的常数界与三点不等式；
   - `qR := (d q_K - q_H)/(d-1) = q_K - (q_H - q_K)/(d-1)` 用于 PL 分子 `P0 - X + Y` 及 Dirichlet 尾界。
   二者一般不同（`qR = qS - 2(q_H-q_K)/(d-1)`）。任务原文将 `q* := ((d-2)q_K+q_H)/(d-1)` 同时用于 `X+Y` 与 `P0-X+Y`，应理解为需要分别取 `qS` 与 `qR`。
2. **不要使用单个 `q_ψ ≥ 0`**：非平凡射线特征的 Dirichlet 系数未必非负。正确路线：`classCharacterQStarS κ` 是 `q_K` 与 `q_H` 的非负凸组合，由 `fieldQ_nonneg` + `fieldQ_le_finrank_rationalQ` 得 `0 ≤ qS(11/10)` 与 `qS(3/2) ≤ 6 qℚ(3/2)`（系数 `((d-2)*3 + 3d)/(d-1) = 6`）。
3. **`ξ_H'/ξ_H = S` 仅 d=2**；一般 d 使用组合 `classCharacterS κ σ := ((d-2) ξ_K'/ξ_K(σ) + ξ_H'/ξ_H(σ))/(d-1)`，并证明 σ>1 时 `classCharacterS κ σ = S k28LogDiscriminant (classCharacterQStarS κ) σ`（`classCharacterS_eq_S`）。三点不等式由 K、H 各自的 `threePoint_xiLogDerivReal_of_ERH` 非负线性组合得到。
4. **构造器需要 `hsmall`**：最终 `classCharGenerationAnalyticInput (κ) (hκ) (hsmall) (hERHK) (hERHH) (hERHQ)`；`no_classCharacterObstruction_501264` 同参数（`hsmall : ∀ v : New.FinPlace K28Cubic.K, v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1`）。
5. **E3 → hsmall 覆盖 degree-2/3 素理想**：`hsmall_of_allSmallPrimeCover` 通过 `allSmallPrimeCover`（素范数）与 `K28CubicCoverage.smallPrimeClasses_subset_closure_primeNorm` 得到所有 `New.FinPlace`（含非素范数与分歧素点）的消去。
6. **命名**：`New.FinPlace K` 是 `HeightOneSpectrum (𝓞 K)` 的 abbrev；OAI 的任意 κ ERH 包装命名为 `completedXiERH_classQuadraticH_character_of_oai`（旧名 `completedXiERH_classQuadraticH_of_oai` 已用于二次 `QuadraticObstruction`）。射线特征不要求 `ψ ≠ 1` 即可证 `classCharRay_apply_of_kappa_eq_one`。

### 最终 Lean 文件与定理（全部单文件编译 + 三公理审计；lead 独立审计表编译 exit 0）

- `proof/RouteE/CharacterField.lean`（21 声明）：`classCharacterDegree`, `classCharacterDegree_ge_two`, `finrank_classQuadraticH_eq`, `finrank_rat_classQuadraticH`, `natAbs_discr_classQuadraticH_pow`, `isTotallyReal_classQuadraticH`, `fieldLogDiscriminant_classQuadraticH`, `classCharNontrivial`, `classCharacterL`, `differentiable_classCharacterL`, `classCharacter_P_factorization`, `card_classCharNontrivial`, `classCharRayMod(_ne_bot/_eq_top)`, `classCharRay`, `classCharRay_nonprincipal`, `norm_classCharRay_le_one`, `artinHeckeL_pullback_eq_entireRayHeckeL`, `classCharRay_apply_of_kappa_eq_one`, `classCharRay_vonMangoldt_eq_of_small`。
- `proof/RouteE/CharacterSeries.lean`（21 声明）：`rayReCoeff`, hreal-free `hasSum/summable_dirichletTerm_rayReCoeff`, `rayRealQ_eq_re_logDeriv`, `fieldQ_eq_add_rayRealQ_of_factorization_{finset,prod}`, `dirichletQ_combinedCoeff`, `abs_combinedCoeff_le`, `combinedCoeff_eq_zero_of_lt`, `abs_dirichletQ_combinedCoeff_le`。
- `proof/RouteE/CharacterAnalytic.lean`（36 声明）：`classCharacterQStarS/R`, `classCharacterRCoeff`, `classCharacterS`, `threePoint_classCharacter`, `classCharacterS_eq_S`, `classCharacterQStarS_nonneg/_le_six`, `classCharacterY_re_nonneg`, `classCharacterQStarR_eq_dirichletQ`, `classCharacterQStarR_tail`, `classCharGenerationAnalyticInput`, `no_classCharacterObstruction_501264`。
- `proof/RouteE/IntegralGeneration.lean`（5 声明）：`exists_classChar_of_not_surjective_ordinaryPi`, `surjective_ordinaryPi_of_forall_classChar`, `hsmall_of_allSmallPrimeCover`, `completedXiERH_classQuadraticH_character_of_oai`, **`surjective_ordinaryPi_routeE : Function.Surjective K28OrdinaryPresentation.ordinaryPi`**。
- 独立审计：`research/.../P4_AUDIT.md`（route-audit）、`P4_AUDIT_XI.md`（xi-audit）、`P4_audit_check.lean`（lead；exit 0，40 项 `axioms ok [propext, Classical.choice, Quot.sound]`）。
- 待办/后续：`Surjective ordinaryPi → Surjective (ordinaryPiModTwo ordinaryPrime)` 的 mod-two 桥已按 route-audit 方案加入 `IntegralGeneration.lean`（`surjective_ordinaryPiModTwo_of_surjective_ordinaryPi`、`surjective_ordinaryPiModTwo_routeE`，编译并通过三公理审计）；E4 rank 接线可直接使用 `surjective_ordinaryPiModTwo_routeE` 替代 E2 的 `hgen_routeE_unconditional`（hrows 仍由 line1 非标量聚合 + 标量尾提供）。完整整数类群数/路线 A 的 index 合并由其他任务处理。P4 目标本身已完成，未修改 E0/E2/E3/E4 已验收文件。
