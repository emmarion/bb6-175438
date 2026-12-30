(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle e108_to_xv8_fall e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl
 e197_to_e356_size e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e50_to_e87_run e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e484_cash.
Import List lin3e21_res lin3e35_kap lin3e36_res lin3b1_jump lin3e35_hcr lin3e196_born lin3e213_train lin3e356_width lin3e205_arrival lin3e360_gap
 lin3e360_pair lin3e136_gap lin3e360_lower lin3e205_pair lin3e89_arr lin3e196_short lin3e484_width lin3e89_e83 lin3e108_end lin3s7_blk lin3e89_dig lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma old_offset ka i : (3<=ka)%nat ->
 offsetE ka i=2-room_at ka i.
Proof.
 intro K. unfold offsetE,room_at.
 rewrite (signal ka i K),LpN_eq. lia.
Qed.
Lemma old_bill ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 15*(arriveV ka i+p4 (S (baseE ka))+6*pZ ka+14)=fee15 ka i.
Proof.
 intros K J. pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (F:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact K. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 unfold fee15. rewrite F. rewrite (pre_value ka i K J) in V. fold (price_at ka i) in V.
 ring_simplify in V. ring_simplify. lia.
Qed.
Lemma opening_cells ka : (3<=ka)%nat -> cellsW (W0 (PK ka))=(N.of_nat (PK ka)+2)%N.
Proof.
 intro K. assert (P:(1<=PK ka)%nat) by (unfold PK;lia).
 pose proof (UKg_W0 _ P). pose proof (UKg_gen _ P) as E. rewrite LpN_eq,(kap_K ka K) in E. lia.
Qed.
Lemma old_backoff ka i : (3<=ka)%nat -> (i<=S (i0K ka))%nat ->
 15*(arriveV ka i+bk (baseE ka)-4)=fee15 ka i.
Proof.
 intros K J. rewrite <-(old_bill ka i K J), back_cost by (unfold baseE;lia).
 replace (baseE ka-1)%nat with (PK ka) by (unfold baseE,PK;lia).
 rewrite (opening_cells ka K).
 unfold pZ. assert (showE:Z.of_nat (baseE ka)=2*Z.of_nat (P0K ka)+3) by (unfold baseE;lia).
 assert (R:Z.of_nat (PK ka)=2*Z.of_nat (P0K ka)+2) by (unfold PK;lia). lia.
Qed.
Theorem sent_identity ka i :
 (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*sentE ka i=tok15 ka i.
Proof.
 intros K J.
 pose proof (old_bill ka i K ltac:(lia)) as V.
 pose proof (gk_GK ka K i 1) as M. cbn [gk] in M. rewrite Nat.add_1_r in M.
 apply (f_equal Z.of_N) in M. rewrite N2Z.inj_add,N2Z.inj_mul in M.
 change (Z.of_N 16) with 16 in M.
 assert (F: fZ ka=4*(3*Z.of_N (LpN (P0K ka))+1)).
 { unfold fZ,wZ. rewrite <-(WWZ ka K),pow4_L. reflexivity. }
 unfold sentE,pair_width. rewrite (old_offset ka i K),Nat2Z.inj_add,
   (generated_width ka i K ltac:(lia)),(generated_width ka (S i) K ltac:(lia)).
 unfold tok15,room_at,dZK in *.
 assert (R:Z.of_nat (baseE ka)=2*pZ ka+3) by (unfold baseE,pZ;lia). unfold pZ in *. lia.
Qed.
End lin3e484_cash.

Module lin3e484_both.
Import List lin3e35_kap lin3e36_res lin3e196_born lin3e36_resK lin3e213_train lin3e208_value lin3e360_gap lin3e360_pair lin3e205_pair
 lin3e89_e83 lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_unit lin3e9_inv lin3e484_cash lin3e480_prices lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount := tok1.
Lemma sent_amount ka i :
 (3<=ka)%nat -> (i<=i0K ka)%nat ->
 amount ka i=sentE ka i.
Proof. intros K J. pose proof (sent_identity ka i K J). unfold amount, tok1. lia. Qed.
End lin3e484_both.

Module lin3e486_align.
Import List lin3t_round lin3e35_kap lin3e36_res lin3c3_marker lin3e38_lvk lin3e36_resK lin3e360_gap lin3e89_climb lin3e89_pop lin3e89_e83 lin3e89_tokj
 lin3e83_law lin3e92_inv lin3e484_cash lin3e484_both lin3e9_unit lin3s3_fdesc lin3e205_turn lin3e484_pre lin3e92_crossz lin3e115_e2 lin3e93_sweep
 lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e82_word lin3e216_room lin3e213_train lin3e356_width lin3e208_value lin3e205_pair lin3e205_arrival
 lin3e360_pair lin3e136_gap lin3e89_arr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The bound in fitsK is on the absolute end of the pair. *)
Definition fits_at ka i := 4*(i+2)+2*ka+8<=PbK ka.
Lemma fits_strip ka i : 4<=ka -> i<=12*ka -> fits_at ka i.
Proof. intros K J. pose proof (pK_big ka ltac:(lia)). unfold fits_at,PbK,pK in *. lia. Qed.
Lemma amount_full ka i : 4<=ka -> fits_at ka i -> (2<=tok1 ka i)%Z.
Proof.
 intros K J. assert (H:3<=ka) by lia.
 destruct (le_dec i (i0K ka)) as [A|A].
 - fold amount. rewrite (sent_amount ka i H A).
   pose proof (high_value ka i H A). pose proof (offset_bounds ka i H ltac:(lia)).
   pose proof (PZ ka H). pose proof (lZ ka H).
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as L. rewrite <-p4_eq in L.
   pose proof (four_pos (S (baseE ka))). unfold sentE,baseE in *. lia.
 - set (a:=i-i0K ka). assert (E:i=i0K ka+a) by (unfold a;lia).
   assert (F:fitsK ka (a+2)) by (unfold fits_at in J;unfold fitsK;lia).
   rewrite E. pose proof (tok1_ge ka _ H F a ltac:(lia)). lia.
Qed.
Lemma pre_wipe ka i v g l r :
 4<=ka -> i<=i0K ka -> paid_gap ka i v g ->
 wipe_to ka i v l r (child_gap ka i g l r).
Proof.
 intros K J Pay. assert (H:3<=ka) by lia.
 set (q:=baseE ka).
 assert (Q:2<=q) by (unfold q,baseE;lia).
 assert (V:(12*Z.of_nat q<=arriveV ka i)%Z).
 { pose proof (PZ ka H). pose proof (lZ ka H).
   pose proof (high_value ka i H J).
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as F.
   rewrite <-p4_eq in F. unfold q,baseE. lia. }
 assert (Cost:(Z.of_nat g=Z.of_nat v+offsetE ka i-arriveV ka i-bk q)%Z).
 { pose proof (old_offset ka i H).
   pose proof (old_backoff ka i H ltac:(lia)) as B. fold q in B.
   unfold paid_gap in Pay. lia. }
 assert (A:(startCost ka<=Z.of_nat v)%Z).
 { pose proof (offset_bounds ka i H ltac:(lia)). pose proof (back_cost q Q).
   eapply Z.le_trans with (m:=p4 (S q));[|lia].
   unfold startCost. apply compare_p4. unfold q,baseE,PbK. lia. }
 destruct (pair_wipe ka i v H J A) as (X & n & Len & E & Path).
 pose proof (arrival_width _ _ _ _ _ (fun l r=>bare_rear _ _ _ l r _ (start_big ka v A) (Path l r))) as W.
 pose proof (shift_gap ka i v H J A) as Shift.
 set (G:=gap4 ka i v) in *.
 set (I:=(arriveV ka i-Z.of_nat G)%Z).
 assert (Price:(-(I+bk q)=Z.of_nat g)%Z) by (unfold I;lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro T;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 pose proof (backoff K1 0 q I X (N.of_nat G) Q M ltac:(unfold I;lia) ltac:(lia)) as Step.
 intros Kt W0 r0 A1 B1 C1. eapply progress_evstep_trans;[exact (Path l r Kt W0 r0 A1 B1 C1)|].
 destruct (Step l n (mk6 *> r)) as (t & Run & T & _).
 assert (Y:Z.of_nat t=sentE ka i).
 { unfold sentE. fold q. unfold I in T. cbn [tofs] in T. lia. }
 unfold child_gap. fold amount. rewrite (sent_amount ka i H J),<-Y,Nat2Z.id.
 rewrite Price,Nat2Z.id in Run.
 replace (q-1) with (PK ka) in Run by (unfold q,baseE,PK;lia).
 rewrite Nat2N.id in Run. destruct (W0_facts (PK ka) ltac:(unfold PK;lia)) as (_ & _ & _ & E0 & _).
 rewrite E0. exact Run.
Qed.
Theorem wipe_at ka i v g l r :
 4<=ka -> fits_at ka i -> paid_gap ka i v g ->
 wipe_to ka i v l r (child_gap ka i g l r).
Proof.
 intros K J. destruct (le_dec i (i0K ka)) as [B|B].
 - exact (pre_wipe ka i v g l r K B).
 - replace i with (i0K ka+(i-i0K ka)) by lia.
   apply (aligned_wipe ka (i-i0K ka) (i-i0K ka+2));[lia|unfold fitsK,fits_at in *;lia|lia].
Qed.
End lin3e486_align.

Module lin3e494_front.
Import List lin3r_rules lin3r_round lin3w_episodes lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e134_tok lin3e484_both lin3e484_pre
 lin3e13_turn lin3e212_merge lin3e486_front lin3e35_kap lin3k_phi.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Export lin3e486_front.
Notation stripe := lin3e221_blocks.blocks.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Definition returned ka i t l m r :=
 walkS l (stripe ka i t) (N.of_nat (5+m)) r.
End lin3e494_front.

Module lin3e485_clock.
Import lin3e220_choice lin3e221_place.
Local Open Scope Z_scope.
Definition reserve10 ka := gapAfter ka 8 0 (countM ka 6 2).
End lin3e485_clock.
