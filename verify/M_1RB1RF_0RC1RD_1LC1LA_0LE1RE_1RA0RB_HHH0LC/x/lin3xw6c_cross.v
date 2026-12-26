From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e105_skel lin3e126_foldz lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e38_sz lin3e701_range lin3e705_price lin3e774_residue lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_tight lin3f16_price lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3m2_ahalf lin3r_round lin3r_rules lin3v07_mpass lin3v08_short lin3v08_site lin3v08_word lin3w_wipe lin3x07_sser.
From L3 Require lin3e704_hidden lin3e707_token lin3e9_ret lin3v07_zero lin3xh4_merge lin3xh4_ser.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight.
Local Opaque upperP.
Local Opaque freeAtO.
From L3 Require lin3xh4_ssite lin3e787_pair lin3f01_site lin3e787_shift lin3e700_space lin3xs4_stop lin3e224_rear lin3e223_cycle lin3e448_cross lin3e699_guard lin3e712_rest lin3e91_chain lin3e707_token.
From L3 Require Import lin3e221_place lin3e224_rear lin3e223_cycle lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter.
From L3 Require Import lin3xv3_num.
From L3 Require lin3f01_tight lin3xu9_band lin3xu9_hstep lin3xu9_two lin3xv3_hstep lin3xu9_lift lin3xu9_route lin3xu9_site lin3xt6_core lin3xt6_route lin3h96_series lin3e787_pair lin3e787_after lin3e699_guard lin3e700_space lin3f01_site lin3e712_rest lin3e91_chain lin3e701_range lin3i39_tail lin3xs4_stop lin3v20_cross2 lin3h94_cross lin3e774_residue lin3e772_index lin3f11_trail lin3f11_walk lin3h94_fold lin3e224_class lin3e224_rear lin3e223_cycle lin3e308_test lin3e308_gate.
(* lin3xw6c_cross (gen.py after lin3xv3_cross): cross_tail for EVERY 75/16 < R <= 5 (75 Y < 16*2^pK in place of 19208 Y <= 4091*2^pK).  No register, no old base. *)
From L3 Require Import lin3xu9_two lin3xv3_cross.
From L3 Require lin3xw6c_band lin3xw6c_hstep.
Local Opaque lin3xw6c_band.high_window_all.
Theorem cross_tailA o n Fb h0 t w (Rr:list run) c nn :
 let ka:=level n in let a1:=trailIndexO ka o h0 in let h:=S h0 in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h0 -> fitsK ka nn -> a1+1<=nn -> 3<=t -> 2*h+4<=cntA (S n) o ->
 valOKh ka (i0K ka+(a1-2)) (t+1) -> valOKh ka i (t+2) -> expOK i (2+t) ->
 (75*Yq ka i (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> gapSizeR ka w ->
 slot n o h0 t (Placed w) (Lres (S n) Fb) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\ dropsRearR ka vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\
  tailAtO o n (Lres (S n) Fb) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka a1 h a i I1 F Fn T3 N V1 V2 Ex2 Band P5 Cap Gs Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (slot_indexO ka o h0 I1) as (A1 & X1 & _). fold a1 in A1,X1.
 assert (Fa:4<=a /\ firstIndex o h=i0K ka+a /\ a1+2=a /\ i0K ka+(a1-2)+2=i).
 { clear - I1 A1 X1. unfold i,a,a1,h,trailIndexO,pairBase,firstIndex in *. lia. }
 destruct Fa as (A4 & X & Ea & Ei).
 destruct (placed_trailO o n h0 t w (Lres (S n) Fb) Rr c nn I1 F ltac:(fold ka a1;lia) ltac:(lia) V1 Sl) as (_ & Start).
 fold ka a1 in Start.
 assert (Hc:2*h0+2<=cntA (S n) o) by (unfold h in N;lia).
 rewrite (rest_split ka o _ h0 a1 _ K X1 Hc) in Start. fold h in Start.
 rewrite lin3f12_gap.six_gap in Start.
 assert (E6:L6K ka=(6*lin3b1_jump.LpN (PK ka))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite E6 in Start.
 destruct (lin3xw6c_band.high_window_all ka i (2+t) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 destruct t as [|d];[exfalso;lia|].
 replace (2+S d) with (d+3) in Lo,Up,Str,Ex2 by lia. rewrite <-Ei in Lo,Up,Str,Cap,Ex2,V2.
 replace (S d+1) with (d+2) in Cap by lia. replace (S d+2) with (d+3) in V2 by lia.
 destruct (lin3xw6c_hstep.high_stepA ka nn K F i0 a1 d w Rr _ c A1 ltac:(lia) ltac:(lia) ltac:(unfold expOK in *;lia) Cap V2 Lo Up I2 Str Gs Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & Lv & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by lia. rewrite Ei in *.
 replace (d+3) with (2+S d) in Ex2 by lia.
 assert (Cap':(capK ka<=tokJ ka i (S d+1))%Z) by (replace (S d+1) with (d+2) by lia;exact Cap).
 pose proof (cross_series o n h (S d) (L6K ka) A4 X N T3 Ex2 ltac:(fold ka a i;lia) Cap' (N.le_refl _)) as (_ & _ & Fits).
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) (L6K ka) _ _ A4 ltac:(lia) X N Ex2 ltac:(fold ka i;lia) Fits (N.le_refl _) At1) as (dst & Run & End).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[lia|]. split;[exact Rear|]. split;[exact A4|]. exact (conj X End).
Qed.
