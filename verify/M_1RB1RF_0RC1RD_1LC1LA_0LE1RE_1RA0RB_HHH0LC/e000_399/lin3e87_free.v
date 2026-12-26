From BusyCoq Require Helper TM.
From L3 Require lin3b2_rle.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e50_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem free_rounds F s n k l : famOK F -> s <= maxSN F -> 1 <= k -> k <= s ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s - k, n + 3 * k) l 0inf.
Proof.
  intros HF Hs Hk1 Hk.
  destruct (phi_jump_N F s k (usedFN F s k) l (N.to_nat n) 0inf HF Hs Hk (N.le_refl _)) as (t & Ht & R).
  rewrite N.sub_diag in R. change (N.to_nat 0) with 0%nat in R. cbn [lpow Str_app] in R.
  rewrite lin3b2_rle.zeros_inf in R.
  unfold rden. replace (N.to_nat (n + 3 * k)) with (3 * N.to_nat k + N.to_nat n)%nat by lia.
  destruct t as [|t]; [lia|]. exact (multistep_progress _ _ _ _ R).
Qed.
Theorem free_to F s n s0 n0 l : famOK F -> s <= maxSN F -> s0 < s -> 3 * s + n = 3 * s0 + n0 ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s0, n0) l 0inf.
Proof.
  intros HF Hs H0 E.
  pose proof (free_rounds F s n (s - s0) l HF Hs ltac:(lia) ltac:(lia)) as R.
  replace (s - (s - s0)) with s0 in R by lia. replace (n + 3 * (s - s0)) with n0 in R by lia. exact R.
Qed.
