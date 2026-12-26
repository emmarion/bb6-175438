From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e9_inv lin3e27_geo lin3e35_kap lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst lin3e40_lvg lin3e40_reg lin3e40_w3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ClsOb_cz3 : ClsOb (ucz3 lin3k_phi.pA).
Proof. split; [vm_compute; reflexivity|]. split; [apply ucz3_run; left; reflexivity|]. vm_compute. discriminate. Qed.
Lemma uD_cz3 : 0 <= uD (ucz3 lin3k_phi.pA) <= 1000.
Proof. vm_compute. split; discriminate. Qed.
Definition D03K (ka : nat) : Z := 12 * Z.of_nat (PL ka 2) + 16.
Definition M3K (ka : nat) : Z := (4 ^ Z.of_nat (PL ka 2) - (12 * Z.of_nat (PL ka 2) + 16)) / 4.
Definition lo3K (ka : nat) : Z := Z.of_N (RloG (ucz3 lin3k_phi.pA) (PL ka 2)).
Definition c3h (ka : nat) : Z := c3K ka (ka + 7).
Lemma lam3_ge : 2 <= lam3.
Proof. rewrite lam3_eq. apply lamNext_ge. unfold lam2. lia. Qed.
Theorem lvg3_K ka : (3 <= ka)%nat ->
  LvG (ucz3 lin3k_phi.pA) (PL ka 2) (ka + 7) (c3h ka) lam3 (kap3K ka) (lo3K ka) (M3K ka) false (ka + 7) (D03K ka).
Proof.
  intro Hk. exact (lvg_PL (ucz3 lin3k_phi.pA) ka 2 (ka + 7) (c3h ka) lam3 (kap3K ka) false (ka + 7) Hk lam3_ge ClsOb_cz3 uD_cz3
                     (wokG3_K ka Hk) (mwin3_K ka Hk)).
Qed.
Theorem hres3_h ka : (3 <= ka)%nat -> (kap3K ka + (lam3 - 1) * c3h ka) mod mZ (ka + 7) = 0.
Proof.
  intro Hk. apply (hres3_c ka (ka + 7) Hk). unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia.
Qed.
