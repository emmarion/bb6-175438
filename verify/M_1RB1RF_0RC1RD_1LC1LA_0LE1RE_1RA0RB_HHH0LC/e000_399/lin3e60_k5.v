From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_stop lin3e53_e3 lin3e53_q3d lin3e56_k5 lin3e17_val lin3e60_c0 lin3e56_memo lin3k_phi lin3e23_seq lin3e23_seq lin3e22_fam lin3e48_abse lin3e58_eb lin3r20_round lin3b1_jump.
From L3 Require lin3c7_place.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Definition r0_e3 : nat * N * N := cyc0V lv5 (x0Kap 5) q3_G q3_Fb (dtsN 3924) e3_g.
Definition Fb1r : N := snd (fst r0_e3).
Definition g1r : N := snd r0_e3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend lin3r20_round lin3s7_blk lin3e15_psi lin3e15_cross lin3e17_val lin3e22_aend lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e48_abse lin3e50_btrain lin3e51_blife lin3e51_wake lin3e51_wakef lin3e58_eb lin3e56_memo.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_word lin3e17_val lin3e17_law lin3e19_can lin3m2_ahalf lin3e22_climb lin3e22_aend.
From L3 Require Import lin3e22_fam.
From L3 Require Import lin3perf_eb.
(* cyc0V with the linear cell count of lin3c7_place *)
Definition aW (p : nat) (x G : N) : Z :=
  (EvEOf p x + 2 + Z.of_N (cellsW (lin3e1b_fastphi2.blkW2 (S p) (LpN (S p) - 3))) + Z.of_N G + Z.of_N (qK (p - 1)) + 4 * Z.of_nat p + 24)%Z.
Lemma aW_eq p x G : aW p x G = aOf p x G.
Proof. unfold aW, aOf, wFresh. rewrite blkW2_blkN. reflexivity. Qed.
Definition cycW (l : Lv) (x G Fb : N) (hs : list N) (g : N) : nat * N * N :=
  let PF := (2 * lp l + 4 + length hs + 2)%nat in let A := absI (EvEOf (lp l) x - Z.of_N (Fb - 4)) hs in
  (Nat.pred PF,
   Z.to_N (Z.of_N (Z.to_N (16 * A + 16 + 2 * Z.of_nat (length hs + 2) + (aW (lp l) x G - EvEOf (lp l) x) + Z.of_N (Fb - 4) + Z.of_N (sumN hs)))
     - 1 - (Z.of_N (lgSB l) - lgB l) - cUB (lc l) - cKd (lc l)),
   Z.to_N (Z.of_N g - (16 * A + 16) + Z.of_N (baseF (FE PF t1)) - 2 * Z.of_nat PF - Z.of_nat (lin3c7_place.cellsFNW (FE PF t1) 0) - Z.of_N (cW PF)))%Z.
Lemma cycW_eq l x G Fb hs g : cyc0V l x G Fb hs g = cycW l x G Fb hs g.
Proof. unfold cycW. rewrite lin3c7_place.cellsFNW_eq, cW_eq, aW_eq. reflexivity. Qed.
Definition sz_chk (g f : N) (r : nat * N * N) : bool :=
  (N.log2 (snd (fst r)) =? 23548)%N && (N.log2 (g - snd r) =? 23548)%N && (N.log2 f =? 7849)%N && (snd r <? g)%N.
Lemma sz_of g f r r' : r = r' -> sz_chk g f r' = true ->
  (N.log2 (snd (fst r)) =? 23548)%N && (N.log2 (g - snd r) =? 23548)%N && (N.log2 f =? 7849)%N && (snd r <? g)%N = true.
Proof. intros -> H. exact H. Qed.
Lemma sizes_e3 : (N.log2 Fb1r =? 23548)%N && (N.log2 (e3_g - g1r) =? 23548)%N && (N.log2 q3_Fb =? 7849)%N && (g1r <? e3_g)%N = true.
Proof.
  unfold Fb1r, g1r, r0_e3. refine (sz_of e3_g q3_Fb _ _ (cycW_eq lv5 (x0Kap 5) q3_G q3_Fb (dtsN 3924) e3_g) _).
  vm_cast_no_check (eq_refl true).
Qed.
