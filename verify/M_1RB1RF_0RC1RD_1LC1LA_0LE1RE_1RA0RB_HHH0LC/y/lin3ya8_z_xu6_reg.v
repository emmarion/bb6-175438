(* lin3ya8_z_xu6_reg: lin3xu6_reg over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e699_pin lin3f01_trail lin3h94_tail lin3x04_stop lin3xs6_z_h96_walk.
From L3 Require lin3e787_stop lin3i08_pass lin3xs6_z_v04_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e220_choice lin3e223_token lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3e136_foldv lin3e731_render lin3e699_guard lin3e712_rest lin3f15_child lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i03_meter lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xs6_z_v04_pass lin3e93_sweep.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e257_measured lin3e395_band lin3e504_hist lin3e659_bound lin3e707_token lin3e714_train lin3e715_saved lin3e787_stop lin3f27_link lin3xs6_z_h97_link lin3xs6_z_i03_front lin3i08_pass lin3xs6_z_i08_root lin3xs6_z_i47_metfront lin3xs6_z_v04_pass lin3v08_fold lin3xs6_z_w48_c_w16_fold.
From L3 Require lin3ex4_pass lin3xs6_z_ex4_pass lin3xs6_z_w48_c_w16_fold lin3e715_saved.
From L3 Require lin3xs6_z_i47_metfront lin3xs6_z_v04_pass lin3i08_pass lin3e395_band.
From L3 Require Import lin3xt6_core lin3ya3_z_xt6_core lin3xt6_route lin3ya3_z_xt6_route lin3ya8_z_xt6_route lin3xt6_three lin3ya3_z_xt6_three lin3ya8_z_xt6_three.
From L3 Require Import lin3xt6_reg lin3ya8_z_xt6_reg lin3xu6_route lin3ya8_z_xu6_route lin3xu6_exit lin3ya8_z_xu6_exit.
From L3 Require lin3ya3_z_xs4_stop lin3xm8_facts lin3xs6_z_i08_root lin3xs6_z_i03_front lin3ex4_pass lin3xs6_z_ex4_pass lin3e787_stop.
From L3 Require Import lin3xu6_reg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Local Notation uT := lin3v08_fold.uT.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Notation onePass := lin3ya3_z_xs4_stop.onePass.
Local Notation readR := lin3xs6_z_ex4_pass.readR.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Lemma size_floor n RT M : RegRoute n RT M -> 128<=upperP (S (S n)+2) /\ 64<=rt_w RT /\ rt_w RT<=3*PK (level n)+20 /\ tailSeed (S n)<=7.
Proof.
 intros _. pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(unfold level;lia))) as Big.
 split;[change (S (S n)+2) with (level n);unfold upperP,Pnx,PK;lia|]. split;[exact (proj1 (rt_size RT))|]. split;[exact (proj2 (rt_size RT))|exact (rt_tag RT)].
Qed.
Theorem two_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=deadW RT (turnsLeft m (19+4*q)) (S (3+2*(q+2))) in
 7<=k -> twoLeanS k -> gs<>[] -> w+length gs<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossTwo src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE (w-1+length gs)) (den rear) dst.
Proof.
 intros RG m k q gs w K7 Tw Ne Lim (h & a & t & g & R & TD & _ & At). pose proof RG as [Er Ex Ld].
 destruct (two_exit_route n RT rear h a t g R (Fb1R m) K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L. fold gs in L.
 rewrite Eh,Et in L,At. fold m in L. fold w in L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (_ & Tg). fold gs in Tg.
 pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as Big.
 pose proof (lin3x04_stop.turns_any n (k-7) (19+4*q) ltac:(fold k;clear -K7;lia) ltac:(fold k q;clear;lia)) as U4. cbv zeta in U4. fold m in U4.
 assert (Mu4:4*(PK k+3)<=turnsLeft m (19+4*q)*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Q64:64<=w).
 { unfold w,deadW. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). rewrite Ex. clear -W1 Tg0 Mu4 U4. lia. }
 assert (Pa:lin3xs6_z_i03_front.passedM (M (Fb1R m)) m false w 3 (trailRuns gs rear) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3xs6_z_h96_walk.deadR. change (S m+2) with k. unfold deadP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct gs as [|g0 gs'] eqn:Eg;[exfalso;exact (Ne eq_refl)|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (lin3xs6_z_i08_root.met_turn _ m w g0 gs' rear mid P0 Tg1 Q64 ltac:(clear -Lim;lia) Pa) as (d1 & R1 & Pa1).
 destruct (lin3xs6_z_i08_root.met_gaps _ m w gs' rear d1 P0 Tg2 Q64 ltac:(clear -Lim;lia) Pa1) as (d2 & R2 & Pa2).
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
 replace (w-1+S (length gs')) with (w+length gs') by (clear -Q64;lia). exact Pa2.
Qed.
Theorem four_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=wordW RT (turnsLeft m (21+4*q)) (S (S (3+2*(q+2)))) in
 7<=k -> fourLeanS k -> w+length gs+1<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossFour src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.F1 (w+length gs)) (den rear) dst.
Proof.
 intros RG m k q gs w K7 Tw Lim (h & a & t & g & R & TD & _ & At). pose proof RG as [Er Ex Ld].
 destruct (four_exit_route n RT rear h a t g R (Fb1R m) K7 Tw TD) as (Eh & Et & L). fold k q in Eh,Et,L. fold gs in L.
 rewrite Eh,Et in L,At. fold m in L. fold w in L.
 destruct (Ld _ _ _ _ _ _ _ _ L src At) as (mid & Run & e & W' & G' & t' & Qe & Rest). clear L.
 destruct (size_floor n RT M RG) as (P0 & W1 & _ & Tg0). fold m in P0,Tg0.
 destruct (lin3e715_saved.saved_gaps k q K7) as (_ & Tg). fold gs in Tg.
 assert (Q64:64<=w).
 { unfold w,wordW. fold k m. change (lin3h94_tail.tailSeedO false m) with (tailSeed m). clear -W1 Tg0. unfold PK. lia. }
 assert (En:metAt (M (Fb1R m)) m (lin3xs6_z_v04_pass.mergedR (p4 (upperP (S m+2))) false w 3) (den (trailRuns gs rear)) mid).
 { exists e,W',G',t'. split;[|exact Rest]. unfold lin3xs6_z_v04_pass.mergedR. change (S m+2) with k. unfold wordP in Qe. fold k m in Qe. rewrite Er,Ex in Qe. exact Qe. }
 unfold lin3xs6_z_v04_pass.mergedR in En.
 change (upperP k) with (upperP (S m+2)) in Tg,Lim |- *.
 destruct (lin3xs6_z_i47_metfront.met_entered_any _ m true w 3 _ _ mid P0 Tg Q64 ltac:(clear -Lim;lia) (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Theorem two_pass_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=deadW RT (turnsLeft (S n) (19+4*q)) (S (3+2*(q+2)))-1 in
 k=z+7 -> twoLeanS k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.FE w (18+4*q+1) -> onePass n (M (Fb1R (S n))) lin3f27_link.FE w.
Proof.
 intros RG k q w Kz Tw Sz. assert (K:7<=k) by (clear - Kz;lia). pose proof Tw as (Stop & _). fold q in Stop.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 destruct (lin3xm8_facts.two_facts n z Kz Stop) as (_ & _ & _ & _ & _ & Lq). fold k q in Lq.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold onePass. cbv zeta. fold k q. intros rear c Site. rewrite <-Len in Rm,Lq|-*.
 destruct (two_site_any n rear c K Tw Site) as (c1 & R0 & Ts).
 destruct (two_reading_reg n RT M rear c1 RG K Tw ltac:(fold k q;intro E;rewrite E in Lq;cbn [length] in Lq;clear -Lq;lia) ltac:(clear -Rm;fold k q;unfold w in Rm;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem four_pass_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=wordW RT (turnsLeft (S n) (21+4*q)) (S (S (3+2*(q+2)))) in
 k=z+7 -> fourLeanS k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.F1 w (18+4*q+3) -> onePass n (M (Fb1R (S n))) lin3f27_link.F1 w.
Proof.
 intros RG k q w Kz Tw Sz. assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3xs6_z_w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 unfold onePass. cbv zeta. fold k q. intros rear c Site. rewrite <-Len in Rm|-*.
 destruct (four_site_any n rear c K Tw Site) as (c1 & R0 & Ts).
 destruct (four_reading_reg n RT M rear c1 RG K Tw ltac:(clear -Rm;fold k q;unfold w in Rm;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
