From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3b1_jump lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3s7_blk lin3e197_turn lin3e209_supply lin3e36_resK lin3e89_pop lin3e210_pair lin3e115_entry lin3e212_merge lin3e83_law lin3e9_unit lin3e20_zone lin3e35_wok lin3e94_reg lin3e115_e2 lin3e212_place lin3e92_inv lin3e92_crossz lin3e27_merge lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma next_scale ka : (1<=ka)%nat -> P0K (S ka) = (4*P0K ka+11)%nat.
Proof.
 intro K. unfold P0K,lK. replace (S ka-1)%nat with (S (ka-1)) by lia.
 rewrite LpN_S. lia.
Qed.
Definition avail ka a v := (N.of_nat (tailgap ka a v) - 4)%N.
Definition shortfall ka a v rho n :=
 let P:=PK ka in let r:=remT ka (i6K ka a) 2 in
 (rho < LpN (PEof P))%N /\
 Z.of_N (demand P rho) = lin3e212_merge.debit P r /\
 3*Z.of_N rho + Z.of_N n + 3 = (128 * 4 ^ Z.of_nat P + 1) * r + OGc (S P) (KR P) true /\
 4096 <= Z.of_N (avail ka a v) <= 3*p4 (S (tsize (P0K ka))) /\
 4 ^ Z.of_nat (PEof P) < Z.of_N (demand P rho) /\
 (avail ka a v < demand P rho)%N.
Lemma scales ka : (3<=ka)%nat ->
 3*p4 (S (tsize (P0K ka))) < 4^Z.of_nat (PEof (PK ka)).
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (tsize (P0K ka))).
 eapply Z.lt_le_trans with (p4 (S (S (tsize (P0K ka))))).
 - rewrite base_scale. lia.
 - rewrite p4_eq. apply Z.pow_le_mono_r;unfold tsize,PEof,PK;lia.
Qed.
Lemma tests ka a : (3<=ka)%nat -> EntryOKb ka a=true ->
 let i:=i6K ka a in
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2) /\ valOK ka i 2 /\
 capK ka <= tokJ ka i 2 /\ bandT ka i 2 /\ mwB ka a = true.
Proof.
 intros K B i. unfold EntryOKb in B. fold i in B.
 rewrite !Bool.andb_true_iff,!Z.leb_le in B.
 assert (D:vOKs ka i 2=true) by tauto.
 apply vOKs_ok in D.
 split;[tauto|]. split;[exact D|]. split;[tauto|]. split;[|tauto].
 apply (bandR_ok ka K);[lia|unfold expOK,valOK in *;lia|tauto].
Qed.
Definition two_more ka a l :=
 resN l [lin3e78_old.chk ka (i6K ka a); lin3e78_old.chk ka (S (i6K ka a))].
Theorem pair_short ka nn a v l R :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 EntryOKb ka a=true ->
 p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))) ->
 exists rho n, shortfall ka a v rho n /\
 atNext ka a v (two_more ka a l) R -[tm]->+
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> R) rho n.
Proof.
 intros K F A B V.
 destruct (place ka nn a v K F ltac:(lia) B V) as (T & Run).
 destruct (tests ka a K B) as (G & D & C & W & M).
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as HX. unfold i4K in X,G,g.
 destruct (reach_merge ka nn K F a l X (mk6 *> R) g (N.of_nat (tailgap ka a v))
  (hK ka) _ A ltac:(unfold X;lia) ltac:(unfold X;lia)
  ltac:(unfold g,X;lia) D C W ltac:(lia) eq_refl M) as (rho & n & I & U & E & O & P).
 exists rho,n. split.
 - unfold shortfall. cbv zeta. split;[exact I|]. split;[exact E|]. split;[exact O|].
   pose proof (scales ka K). unfold avail. lia.
 - eapply progress_trans;[exact (Run _ R)|exact P].
Qed.
