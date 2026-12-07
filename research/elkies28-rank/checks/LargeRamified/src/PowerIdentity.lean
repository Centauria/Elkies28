import ElevenCore
open Polynomial hiding eta
open NumberField
namespace Elkies28.ElevenFibreFinal
open Elkies28.K28EtaGenerator Elkies28.K28PrimeThree
noncomputable section
def EtaD : ℤ := -69043295714402138353376748510210837676894689434302674
def EtaC : ℤ := -477846132838016545483767311994021463925059998869756371697804672685402165684154843
def EtaB : ℤ := 1286292667421777548566287022027195060870
lemma eta_theta_identity :
    (EtaD : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
    EtaC + EtaB*xi + xi^2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA,K28Cubic.cubC] at hr
  simp only [EtaD,EtaC,EtaB,xi,xiD,K28Cubic.c1,K28Cubic.k,K28Cubic.cubA,K28Cubic.cubC]
  field_simp
  linear_combination ((6873035683991893674993858498 : K28Cubic.K) - AdjoinRoot.root K28Cubic.hQ)*hr
end
end Elkies28.ElevenFibreFinal
