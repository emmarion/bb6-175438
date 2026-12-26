From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma HyB_const n : 1 <= n -> (0 <= z1k n - Kturn (pk n - 1) + Uout (pk n - 1))%Z.
Proof.
  intro Hn. pose proof (pk_ge n) as Hpk. set (p := pk n - 1).
  assert (Hp : 1 <= p) by (unfold p; lia).
  pose proof (Ul_top p Hp) as U.
  destruct (UO_step p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos p); lia)) as (c & E & Hc & _).
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in E by lia.
  assert (Hz : (4 <= z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  unfold Kturn, Uout. destruct Hc as [-> | ->]; lia.
Qed.
