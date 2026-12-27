(* 10 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d28_to_d44_partial e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn
 e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e331_pack_to_pack
 e33_to_e115_p10 e448_to_f23_slots e477_to_f03_head e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e54_to_zg_touch e683_to_e758_ice
 e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e741_to_v11_wordall e77_to_perf_ta e82_to_e90_run e84_to_e714_step e84_to_zq_form
 e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life e98_to_e240_wake f11_to_f80_f12_child f14_to_v07_marg f14_to_v16_word m1_to_m2_reent
 v07_to_xb8_zeron v07_to_xs8_lad v16_to_xt6_lser w58_to_xs8_ladfold.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x48_law.
Import List lin3e17_val lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e126_foldz lin3f79_pot lin3f79_base lin3v07_cell lin3v07_marg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lval mqZ mdZ mrZ mfZ.
Lemma vfrzE_law s p g2 s1 W G : vfrzE s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (p-1) (N.to_nat (g2-bneedG p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzE in H.
 destruct k;try discriminate H.
 destruct (Nat.even (bres Iv)) eqn:CO;[|discriminate H].
 destruct (bchkG p g2) eqn:CB;[|discriminate H].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold frz2F in H.
 brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vshort_okL s p g a : vshort s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vshort. destruct (vfrzE s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN (p-1))) as [v|] eqn:E2;[|discriminate]. intro H.
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN (p-1)) u v E2) (vendC_okL v false (g-bneedG p) a H)) as B.
 intros W G HR l n r.
 destruct (vfrzE_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1).
 pose proof (vfrzE_law s p g u W G E1 HR) as F1.
 destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & C2 & L2).
 exists W2,G2,n2. split;[exact HR2|]. split.
 - eapply evstep_trans;[exact R1|exact R2].
 - rewrite fbL_len in C1,F1. change (length (endc false)) with 14%nat in *. unfold Law in *. split;lia.
Qed.
End lin3x48_law.

Module lin3xi3_cell.
(* The collision of the two frozen words as a fold on the register (kind, head, pairs, value). *)
(* e, the room left; R, the blanks behind the last debris of the refrozen word; Y = need + R, the gap behind it *)
Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3e0_fastphi lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e105_skel
 lin3e107_cfold lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank
 lin3i03_meter lin3e93_frz lin3e98_frz0 lin3e136_frz lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3e93_sweep.
Local Opaque p4 lin3e111_marg.BQ vmk vend.
Definition vlow (s : sst) (p : nat) (X0 : N) : option sst :=
 match s with
 | (KE,[hd],q,Iv) =>
   if Nat.eqb (bres Iv) 0 then
    (if andb (andb (andb (Z.leb (Z.of_nat hd) 1) (Z.leb 0 (lval [hd] q Iv)))
         (Z.leb (2*lval [hd] q Iv+4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+16) (8*p4 q*(Z.of_nat hd+1))))
         (Z.leb (4*(mf0Z (Z.of_nat q)+1)+12*Z.of_nat q+12) (Z.of_N X0))
     then Some (KE,[],S q,(-2*Iv-4+8*p4 q-Z.of_N X0)%Z) else None)
   else None
 | _ => None
 end.
End lin3xi3_cell.

Module lin3xu4_word.
(* The frozen word behind a register on KE with residue 0 and head digit 1 (zero_word) or 0 (zeroN_word), in both step relations (StepB). *)
Import lin3r_rules lin3e17_val lin3e51_wakef lin3e105_skel lin3e714_reserve lin3e714_train lin3e111_marg lin3f10_guard lin3f14_frozen lin3e82_word
 lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3k_phi lin3b1_jump
 lin3d25_train lin3e50_btrain lin3e51_wake lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e93_sweep lin3v07_zero.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend lin3e131_foldw.frz1F p4 BQ.
Theorem zeroN_motion s p g a : lin3xb8_zeron.vzeroN s p g=Some a ->
 StepM s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold lin3xb8_zeron.vzeroN. intro H.
 destruct (lin3xb8_zeron.vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 assert (OK:StepOKC s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a).
 { pose proof (StepOKC_trans u _ _ v _ _ a (vtrainC_ok (dtsN p) u v E2) (vendC_ok v false (g-bnE p) a H)) as B.
   intros W G HR l n r. destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
   destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2,G2,n2. split;[exact HR2|]. split.
   - eapply evstep_trans;[exact R1|exact R2].
   - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia. }
 split;[exact OK|]. intro A.
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G R 0inf 0 0inf)
   as (X & Y & n & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ E2) as T. rewrite dtsN_length in T.
 pose proof (end_rank _ _ _ _ H) as ER.
 assert (WK:rank s<=rank u<=rank s+2 /\ canStart s /\ (bnE p<=g)%N).
 { clear -E1. destruct s as [[[k hd] q] I]. unfold lin3xb8_zeron.vfrz0n in E1. destruct k;try discriminate E1.
   destruct hd as [|x hd];[|discriminate E1].
   destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres I) 0)) eqn:C0;[|discriminate].
   apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg.
   split;[|split;[|exact Hg]].
   - price_branches E1.
   - lower_cases E1. }
 destruct WK as (WK & FL & Hg).
 assert (WP:(Z.of_nat (length (fzBL p (N.to_nat g)))<=68*p4 p+Z.of_N (g-bnE p))%Z).
 { pose proof (lin3e758_width.cell_rate p) as CR. pose proof (frz_room0 p) as HN.
   unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
 exact (frozen_cost s p (g-bnE p)%N _ v a A FL ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E2) H) WP).
Qed.
Section Pot.
Import lin3f79_pot lin3f79_base.
Local Open Scope Z_scope.
Local Opaque lval mf0Z.
Lemma cells0 p g : (bnE p<=g)%N ->
 Z.of_nat (length (fzBL p (N.to_nat g)))<=14+Z.of_N (g-bnE p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intro H. pose proof (frz_room0 p) as HN. unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length rl rtl] in *.
 pose proof (lin3d18_late.Lp_ge p). rewrite LpN_eq. unfold bnE in *. lia.
Qed.
Lemma mf0Z_pos q : 0<=mf0Z (Z.of_nat q).
Proof. rewrite mf0_Z. lia. Qed.
Lemma vfrz0_law s p g s1 W G : vfrz0 s p g=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrz0 in H.
 destruct k;try discriminate H. destruct Hd as [|hd [|x Hd]];try discriminate H.
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv [hd] q Iv HH) as LO. rewrite fbL_len.
 pose proof (mf0Z_pos q) as MP.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cells0 p g Hg) as CL.
 brk H;props;getS H s1;fin2 HH q.
Qed.
Lemma vfrz0n_law s p g s1 W G : lin3xb8_zeron.vfrz0n s p g=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold lin3xb8_zeron.vfrz0n in H.
 destruct k;try discriminate H. destruct Hd as [|hd Hd];[|discriminate H].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv [] q Iv HH) as LO. rewrite fbL_len.
 pose proof (mf0Z_pos q) as MP.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cells0 p g Hg) as CL.
 cbv zeta in H. brk H;props;getS H s1;fin2 HH q.
Qed.
Lemma vzero_okL s p g a : vzero s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H. apply StepOKL_intro;[exact (proj1 (zero_motion _ _ _ _ H))|]. intros W G HR. unfold vzero in H.
 destruct (vfrz0 s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN p) u v E2) (vendC_okL v false (g-bnE p) a H)) as B.
 pose proof (vfrz0_law s p g u W G E1 HR) as F1.
 destruct (vfrz0_ok s p g u E1 W G HR 0inf O 0inf) as (W1 & G1 & n1 & HR1 & _).
 pose proof (StepOKL_law _ _ _ _ _ _ B HR1) as L. rewrite fbL_len in F1. change (length (endc false)) with 14%nat in *. unfold Law in *. lia.
Qed.
Lemma vzeroN_okL s p g a : lin3xb8_zeron.vzeroN s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H. apply StepOKL_intro;[exact (lin3xb8_zeron.zeroN_run _ _ _ _ H)|]. intros W G HR. unfold lin3xb8_zeron.vzeroN in H.
 destruct (lin3xb8_zeron.vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN p) u v E2) (vendC_okL v false (g-bnE p) a H)) as B.
 pose proof (vfrz0n_law s p g u W G E1 HR) as F1.
 destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G HR 0inf O 0inf) as (W1 & G1 & n1 & HR1 & _).
 pose proof (StepOKL_law _ _ _ _ _ _ B HR1) as L. rewrite fbL_len in F1. change (length (endc false)) with 14%nat in *. unfold Law in *. lia.
Qed.
End Pot.
Import lin3xt6_core.
Lemma shortB s p g a : lin3v07_marg.vshort s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (lin3v07_marg.short_motion _ _ _ _ H)|exact (lin3x48_law.vshort_okL _ _ _ _ H)]. Qed.
Lemma zeroB s p g a : vzero s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (zero_motion _ _ _ _ H)|exact (vzero_okL _ _ _ _ H)]. Qed.
Lemma zeroNB s p g a : lin3xb8_zeron.vzeroN s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (zeroN_motion _ _ _ _ H)|exact (vzeroN_okL _ _ _ _ H)]. Qed.
End lin3xu4_word.

Module lin3xu4_walk.
(* Route-free.  The register's pass over a trail with a whole head (lin3f11_walk.seriesW) behind which stand a hidden token v, the short child's gap g (g mod 4 = 0) and the frozen word:
   the stop MergeTwo with the shorter child.  x = the head digit (1 pinch, fold, line; 0 child), f = the side it starts on.
    *)
Import List lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core.
Local Notation leavingM := lin3f11_walk.leavingM.
Local Notation seriesW := lin3f11_walk.seriesW.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition leavingX r k (x:nat) b w d := match x with 0 => leavingM r k b w d | _ => leaving_r r k b w d end.
Definition offY (x:nat) (f:bool) u := match x with 0 => offM f u | _ => if lastSide f u then 1 else 0 end.
Lemma offY_step x f u : 1<=u -> offY x f (S u)+2=offY x (negb f) u+gainX x f.
Proof. intro U. destruct x;cbn [offY gainX];[exact (offM_step f u U)|]. rewrite nextSide. reflexivity. Qed.
Lemma offY_le x f u : offY x f u<=2.
Proof. destruct x;cbn [offY];[unfold offM;destruct (Nat.even u),f;clear;lia|destruct (lastSide f u);clear;lia]. Qed.
Theorem series_walkY r k G n t u os x : x<=1 ->
 rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2+offY x f u<=lin3e707_train.ceiling k+t ->
 phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepB s obj len d /\ leavingX r k x b w d /\ q+u*(PK k+3)<=w+1 /\
  Forall (broad k) xs /\
  w+length xs+1+t=q+u*(PK k+3)+n+offY x f u /\
  (forall R,den (runsL k os R) 0inf=obj (lin3d25_train.trainR (List.map N.to_nat (xs++[G])) (den R 0inf))).
Proof.
 intros X01 R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   assert (X:exists a w,lin3e93_sweep.vobj s (view k o)=Some a /\ leavingX r k x f w a /\ q+(PK k+3)<=w+1 /\ w+length xs+1+(m+1)=q+(PK k+3)+n+offY x f 1).
   { destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
     - assert (F1:phaseM r k f q s) by (destruct f;exact F).
       destruct (word_readM r k G n m o f q s R0 K Q ltac:(lia) D F1) as (a & E & A).
       exists a. eexists. split;[exact E|]. split;[exact A|]. replace (offY 0 f 1) with 1 by (destruct f;reflexivity). lia.
     - assert (F1:phase_r r k f q s) by (destruct f;exact F).
       destruct (word_read_r r k G n m o f q s R0 K Q ltac:(lia) D F1) as (a & E & A).
       exists a. eexists. split;[exact E|]. split;[exact A|]. replace (offY 1 f 1) with (if f then 1 else 0) by (destruct f;reflexivity). unfold tip. destruct f;lia. }
   destruct X as (a & w & E & A & W1 & W2).
   exists a,w,xs,(wordSide k o),(lin3e107_cfold.olen [view k o]). rewrite U.
   split;[exact (wordB _ _ _ _ E)|]. split;[exact A|]. split;[exact W1|]. split;[exact B|]. split;[exact W2|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y,markers. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lin3f11_walk.seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (offY_step x f u U1) as OS.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;(clear;lia)|(clear;lia)]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;(clear - G3 N W0;lia)|]. split;[exact B|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
End lin3xu4_walk.

Module lin3xw2_tail.
(* What stands behind the first blank on any rung of the ladder, for both kinds of register (K1, KE): markers ms, the refrozen word fzB w with gap Y,
   then the train of the older word of size P. vtl : the fold; vtl_okL : it is a StepOKL; First, first_join : an event that turns one object into
   another, and its composition. *)
(* the frozen word met on KE at any residue: 0 by lin3v07_zero / lin3xb8_zeron, odd by lin3w58_frzn *)
Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain
 lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep lin3e683_rank lin3v07_zero lin3w58_frzn
 lin3w58_life lin3f79_pot lin3f79_base.
Local Opaque p4 lin3e111_marg.BQ vmk vend lval mfZ mf0Z.
Definition vfrzA (s : sst) (p : nat) (g : N) : option sst :=
  let '(_, Hd, _, Iv) := s in
  if Nat.eqb (bres Iv) 0 then match Hd with [] => lin3xb8_zeron.vfrz0n s p g | _ => vfrz0 s p g end else vfrzN s p g.
Definition vtl (a : sst) (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) : option sst :=
  match vtrain a ms with None => None | Some b =>
  match vfrzA b w Y with None => None | Some c =>
  match vtrain c (dtsN w) with None => None | Some d =>
  match vend d false (Y - bnE w) with None => None | Some u =>
  match vtrain u (dtsN P) with None => None | Some v => vend v false g end end end end end.
Definition tailO (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) (r : side) : side :=
  trainR (List.map N.to_nat ms) (fzB w ([S0]^^(N.to_nat Y) *> fbehind P (N.to_nat g) r)).
Definition tailC (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) : nat := tlenN ms + length (fzBL w (N.to_nat Y)) + length (fbL P (N.to_nat g)).
Section Law.
Local Open Scope Z_scope.
Lemma mfZ_pos q : 0 <= mfZ (Z.of_nat q).
Proof. rewrite mf_Z. lia. Qed.
Lemma cellsN p g : (bnE p <= g)%N -> Z.of_nat (length (fzBL p (N.to_nat g))) <= 14 + Z.of_N (g - bnE p) + 16 * Z.of_N (6 * LpN p) + 1000.
Proof.
  intro H. pose proof (frz_room0 p) as HN. unfold fzBL. rewrite !length_app, flat_len, !lpow_length. cbn [length rl rtl] in *.
  pose proof (lin3d18_late.Lp_ge p). rewrite LpN_eq. unfold bnE in *. lia.
Qed.
Lemma vfrzN_law s p g s1 W G : vfrzN s p g = Some s1 -> Rep s W G ->
  16 * ivS s1 + Z.of_nat (length (fzBL p (N.to_nat g))) <= 16 * ivS s + Z.of_nat (length (fbL p (N.to_nat (g - bnE p)))) + Phi s1 - Phi s.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzN in H. destruct k; try discriminate H.
  destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len.
  pose proof (mfZ_pos q) as MP.
  destruct (nchk p g && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate].
  apply andb_true_iff in C0 as [C0 OD]. unfold nchk in C0. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cellsN p g Hg) as CL.
  assert (B1 : 1 <= Z.of_nat (bres Iv)) by (destruct (bres Iv); [discriminate OD|lia]).
  cbv zeta in H. destruct Hd as [|hd [|x Hd]]; [| |cbn [hok] in HH; discriminate HH]; brk H; props; getS H s1; fin2 HH q.
Qed.
End Law.
Lemma vfrzA_ok s p g s1 : vfrzA s p g = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (List.map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g - bnE p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g - bnE p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g)).
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - exact (lin3xb8_zeron.vfrz0n_ok _ p g s1 H).
  - exact (vfrz0_ok _ p g s1 H).
  - exact (vfrzN_ok _ p g s1 H).
Qed.
Lemma vfrzA_law s p g s1 W G : vfrzA s p g = Some s1 -> Rep s W G ->
  (16 * ivS s1 + Z.of_nat (length (fzBL p (N.to_nat g))) <= 16 * ivS s + Z.of_nat (length (fbL p (N.to_nat (g - bnE p)))) + Phi s1 - Phi s)%Z.
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - exact (lin3xu4_word.vfrz0n_law _ p g s1 W G H).
  - exact (lin3xu4_word.vfrz0_law _ p g s1 W G H).
  - exact (vfrzN_law _ p g s1 W G H).
Qed.
Lemma vfrzA_rank s p g s1 : vfrzA s p g = Some s1 -> rank s <= rank s1.
Proof.
  destruct s as [[[k Hd] q] Iv]. unfold vfrzA. destruct (Nat.eqb (bres Iv) 0); [destruct Hd as [|hd Hd]|]; intro H.
  - unfold lin3xb8_zeron.vfrz0n in H. destruct k; try discriminate H. price_branches H.
  - unfold vfrz0 in H. destruct k; try discriminate H. destruct Hd; [|discriminate H]. price_branches H.
  - unfold vfrzN in H. destruct k; try discriminate H. destruct Hd as [|x [|y hd]]; price_branches H.
Qed.
Lemma wordN_okL s p g d u : (exists s1, vfrzA s p g = Some s1 /\ vtrain s1 (dtsN p) = Some d) -> vend d false (g - bnE p) = Some u ->
  StepOKL s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) u.
Proof.
  intros (s1 & E1 & E2) E3.
  pose proof (StepOKL_trans s1 _ _ d _ _ u (vtrainC_okL (dtsN p) s1 d E2) (vendC_okL d false (g - bnE p) u E3)) as B.
  intros W G HR l n r. destruct (vfrzA_ok s p g s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof (vfrzA_law s p g s1 W G E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. unfold Law in *. split; lia.
Qed.
(* the last two steps apart: they carry the rank *)
Lemma vtl_split a ms w Y P g t : vtl a ms w Y P g = Some t -> exists u v,
  StepOKL a (fun r => trainR (List.map N.to_nat ms) (fzB w ([S0]^^(N.to_nat Y) *> r))) (tlenN ms + length (fzBL w (N.to_nat Y))) u /\
  rank a <= rank u /\ vtrain u (dtsN P) = Some v /\ vend v false g = Some t.
Proof.
  unfold vtl. intro H.
  destruct (vtrain a ms) as [b|] eqn:E1; [|discriminate]. destruct (vfrzA b w Y) as [c|] eqn:E2; [|discriminate].
  destruct (vtrain c (dtsN w)) as [d|] eqn:E3; [|discriminate]. destruct (vend d false (Y - bnE w)) as [u|] eqn:E4; [|discriminate].
  destruct (vtrain u (dtsN P)) as [v|] eqn:E5; [|discriminate]. exists u, v.
  split; [exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL ms a b E1) (wordN_okL b w Y d u (ex_intro _ c (conj E2 E3)) E4))|].
  split; [|split; [exact E5|exact H]].
  pose proof (train_rank _ _ _ E1) as T1. pose proof (train_rank _ _ _ E3) as T3. pose proof (end_rank _ _ _ _ E4) as T4.
  pose proof (vfrzA_rank _ _ _ _ E2) as T2.
  lia.
Qed.
Theorem vtl_okL a ms w Y P g t : vtl a ms w Y P g = Some t -> StepOKL a (tailO ms w Y P g) (tailC ms w Y P g) t.
Proof.
  intro H. destruct (vtl_split _ _ _ _ _ _ _ H) as (u & v & S1 & _ & E5 & E6).
  pose proof (StepOKL_trans _ _ _ _ _ _ _ S1 (StepOKL_trans u _ _ v _ _ t (vtrainC_okL (dtsN P) u v E5) (vendC_okL v false g t E6))) as B.
  intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - unfold tailO, fbehind. rewrite <- lin3e51_wakef.dts_dtsN. exact R2.
  - unfold tailC. rewrite fbL_len. change (length (endc false)) with 14 in Q2, L2.
    unfold Law in *. split; lia.
Qed.
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop := forall W G, Rep s W G ->
  (forall l n r, exists W' G' n', Rep a W' G' /\ cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS a W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
     n' + clS a W' + N.to_nat G' + B = n + clS s W + N.to_nat G + A) /\
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros F S W G HR l n r. destruct (F W G HR) as (R & L). destruct (R l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (S W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - unfold Law in *. split; lia.
Qed.
End lin3xw2_tail.

Module lin3xw2_touch.
(* A register on KE at residue 0 in front of any object that it touches once (hypothesis touch): the two register laws, for a register with head digit h
   (touch_hd) and without digit (touch_nil).
   touchL: the object `short frozen word fzB p, too little room g1, older word` is such an object at every rung of the ladder: the small register that
   wakes finishes i levels, dies at level q = p - i and refreezes there. *)
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e15_psi
 lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair
 lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz lin3e98_frz0 lin3e107_frzv lin3e126_frz2 lin3w58_life lin3w58_desc lin3xs8_lad lin3zg_touch.
Section Touch.
Variables (obj beh : side -> side) (N : nat).
Hypothesis TOUCH : forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^N *> beh r).
Theorem touch_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf0 (length X) + 1) + 12 * length X + 12 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof. exact (touch0_hd obj beh N (fun D K l n r _ => TOUCH D (0 :: K) l n r) h X). Qed.
Theorem touch_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf0 (length X) + 1) + 32 * length X + 8 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> obj r) -[tm]->+ cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof. exact (touch0_nil obj beh N (fun D K l n r _ => TOUCH D (0 :: K) l n r) X). Qed.
End Touch.
(* the ladder: the first blank and what stands behind it *)
Definition lfst (q e i : nat) : nat := match i with O => 3 * e + 20 | S _ => 6 * Lp (q + i) end.
Definition lnxt (q P1 e g i : nat) (r : side) : side := match i with O => lend q P1 e g r | S j => lbeh q P1 e g j r end.
Lemma lbody_eq q P1 e g i r : lbody q P1 e g i r = [S0]^^(lfst q e i) *> lnxt q P1 e g i r.
Proof. destruct i; reflexivity. Qed.
Section Rung.
Variables (q P1 e g i : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Hypothesis HP : q + i + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (q + i) (2 * Lp (q + i) - 1)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = E q e i + 4 * (q + i) + 12.
Lemma walk_any D W : D <> [] -> walk (2 :: stk D) (Tp :: W) = Some (enc (inc_head (D ++ [0])) ++ W).
Proof.
  intro HD. change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
  rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity.
Qed.
Lemma life_walkI D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) (lbody q P1 e g i r).
Proof.
  intro HD. pose proof (Lp_ge5 (q + i) ltac:(lia)) as HL.
  destruct (conjO (q + i) (2 * Lp (q + i) - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp (q + i) - 1 - 1) with (2 * Lp (q + i) - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le (q + i) (2 * Lp (q + i) - 2)) as BD. unfold clO in BD.
  pose proof (room_e q e Hq HE i) as PB.
  set (r1 := g1 - c). assert (EN : g1 = c + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (2 :: stk D)) 2) Y tE _ tE c _ Hc)|].
  eapply evstep_trans; [exact (deep_life q P1 e g Hq HE i r1 HP ltac:(unfold clO, r1; lia) (base l m) (2 :: stk D) r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ (walk_any D (lwt q e i) HD) (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. erewrite rs_lwt by eassumption. apply evstep_refl.
Qed.
Lemma touchL D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(lfst q e i) *> lnxt q P1 e g i r).
Proof.
  intro HS. rewrite <- lbody_eq. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkI (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Rung.
End lin3xw2_touch.

Module lin3xw2_fold.
(* The ladder on the side KE (even turns), as a fold of both words, small register at any level w <= p, both head digits, both step relations (StepB).
   With d = bnE p - g1 the missing room: rung w holds for 2 LpN w <= d <= 8 LpN w up to O(w) (e = 8 LpN w - d). *)
Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry
 lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold
 lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice
 lin3e683_rank lin3i03_meter lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core
 lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold lin3xw2_touch lin3xw2_tail.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN.
Definition vfst (s : sst) (X0 : N) : option sst :=
 match s with
 | (KE,[],q,Iv) =>
   if Nat.eqb (bres Iv) 0 then
    (let F:=(-2*Iv-4+4*p4 q)%Z in let cb:=(4*(mf0Z (Z.of_nat q)+1)+32*Z.of_nat q+8)%Z in
     if andb (andb (andb (Z.leb 1 (Z.of_nat q)) (Z.leb 0 (lval [] q Iv)))
          (Z.leb (2*lval [] q Iv+4*(mf0Z (Z.of_nat q)+1)+32*Z.of_nat q+12) (8*p4 q)))
          (Z.leb cb (Z.of_N X0))
     then (if Z.leb 0 (F-cb) then Some (KE,[0%nat],q,(F-Z.of_N X0)%Z)
           else if Z.ltb F (-5*Z.of_nat q) then Some (KE,[1%nat],q,(F-Z.of_N X0)%Z) else None)
     else None)
   else None
 | _ => vlow s 0 X0
 end.
Theorem vfst_first s X0 obj beh Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
    cfgR l n (enc (2 :: D)) (tc tE *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(N.to_nat X0) *> beh r)) ->
  length Mo <= length Mb + 16 * N.to_nat X0 + 1000 -> vfst s X0 = Some s1 -> First s obj (length Mo) beh (length Mb) s1.
Proof.
 intros EO EB T Bd HV W G HR. split.
 - destruct s as [[[k Hd] q] Iv]. pose proof HR as (Hne & LW & HH & HX). unfold vfst in HV. destruct k; try (destruct Hd; discriminate HV).
   assert (EX : Z.of_N X0 = Z.of_nat (N.to_nat X0)) by lia. set (N0 := N.to_nat X0) in *. rewrite EX in *.
   destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HV].
   + destruct (Nat.eqb (bres Iv) 0) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO. cbv zeta in HV.
     match type of HV with (if ?c then _ else _)=_ => destruct c eqn:C;[|discriminate] end.
     bools. cbn [cfgS clS kT isV] in *. rewrite mf0_Z in *.
     destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EXv & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
     destruct (touch_nil obj beh N0 T X ltac:(clear - H LX;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX;(clear - EL H1;lia)) ltac:(rewrite LX;(clear - H0 N0;lia)))
       as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
     rewrite LX in *. destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
     assert (ES:s1=(KE,[h'],q,-2*Iv-4+4*4^Z.of_nat q-Z.of_nat N0)%Z).
     { cbn [Eh hv] in EXv.
       destruct (0 <=? -2*Iv-4+4*4^Z.of_nat q-(4*(Z.of_nat (mf0 q)+1)+32*Z.of_nat q+8))%Z eqn:C2.
       - bools. apply Some_inj in HV. subst s1. rewrite D0 by (cbn [Eh hv] in A4;lia). reflexivity.
       - destruct (-2*Iv-4+4*4^Z.of_nat q <? -5*Z.of_nat q)%Z eqn:C3;[|discriminate]. bools. apply Some_inj in HV. subst s1.
         rewrite D1 by (cbn [Eh hv] in A4;(clear - A3 A4 C3 D1 EXv;lia)). reflexivity. }
     rewrite ES.
     apply (fin_stepC KE [] Iv W G KE [h'] q (-2*Iv-4+4*4^Z.of_nat q)%Z N0 (4*(mf0 q+1)+32*q+8) X obj beh Mo Mb EO EB).
     * intros l n r. rewrite CO. apply R.
     * lia.
     * exists Z,kk,c. split;[intro E0;subst Z;cbn [length] in A3;lia|]. split;[(clear - A3;lia)|]. split;[cbn [hok];apply Nat.leb_le;exact Hh'|].
       split;[cbn [Eh hv] in EXv|- *;lia|]. split;[(clear - A5;lia)|]. rewrite CO. intros l0 n0 r0. apply progress_evstep. apply RL.
   + unfold vlow in HV. destruct (Nat.eqb (bres Iv) 0) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO.
     match type of HV with (if ?c then _ else _) = _ => destruct c eqn:C; [|discriminate] end.
     bools. apply Some_inj in HV. cbn [cfgS clS kT isV] in *. rewrite EX in *. rewrite mf0_Z in *.
     destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EXv & EXl & R). rewrite ?p4_eq in *. rewrite CO in *.
     destruct (touch_hd obj beh N0 T hd X ltac:(clear - H;lia) ltac:(clear - EXl H2;lia) ltac:(rewrite LX; (clear - EXl H1;lia)) ltac:(rewrite LX; (clear - H0 N0;lia)))
       as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
     rewrite LX in *. rewrite <- HV.
     apply (fin_stepC KE [hd] Iv W G KE [] (S q) (-2 * Iv - 4 + 8 * 4 ^ Z.of_nat q)%Z N0 (4 * (mf0 q + 1) + 12 * q + 12) X obj beh Mo Mb EO EB).
     * intros l n r. rewrite CO. apply R.
     * clear - H0 N0;lia.
     * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [(clear - A3;lia)|]. split; [reflexivity|].
       split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. apply progress_evstep. apply RL.
 - clear T EO EB. destruct s as [[[k Hd] q] Iv]. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   unfold vfst in HV. destruct k; try (destruct Hd; discriminate HV).
   pose proof (low_iv Hd q Iv HH) as LO.
   assert (MP : (0 <= mf0Z (Z.of_nat q))%Z) by (rewrite mf0_Z; lia).
Local Opaque lval mf0Z.
destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HV]; try unfold vlow in HV;
    (destruct (Nat.eqb (bres Iv) 0); [|discriminate]); cbv zeta in HV; brk HV; props; getS HV s1; fin2 HH q.
Local Transparent lval mf0Z.
Qed.
(* the numbers of rung w *)
Definition keE (p w : nat) (g1 : N) : N := (g1 + 8 * LpN w - bnE p)%N.
Definition keX (p w : nat) (g1 : N) : N := (3 * keE p w g1 + 20)%N.
Definition keR (p w : nat) (g1 : N) : N := (6 * LpN (p + 1) - 8 * LpN w - 2 * keE p w g1 - 20)%N.
Definition keY (p w : nat) (g1 : N) : N := (bnE w + keR p w g1)%N.
Definition keZ (p w : nat) (g1 : N) : N := if Nat.eqb w p then keX p w g1 else (6 * LpN p)%N.
Definition keM (p w : nat) (g1 : N) : list N := if Nat.eqb w p then [] else hsL w (p - 1 - w) ++ [keX p w g1].
Lemma trainR_L6 hs : forall r, trainR (List.map N.to_nat hs) r = List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs *> r.
Proof. induction hs as [|h t IH]; intro r; [reflexivity|]. cbn [List.map trainR List.flat_map]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Lemma flat6_len hs : length (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) hs) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [List.flat_map tlenN]. rewrite !length_app, lpow_length, IH. change (length mk6) with 6. cbn [length]. lia. Qed.
Lemma tailO_list ms w Y P g : exists M, (forall r, tailO ms w Y P g r = M *> r) /\ length M = tailC ms w Y P g.
Proof.
  exists (List.flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) ms ++ fzBL w (N.to_nat Y) ++ fbL P (N.to_nat g)). split.
  - intro r. unfold tailO. rewrite trainR_L6, fbehind_L, fzB_L, !Str_app_assoc. reflexivity.
  - unfold tailC. rewrite !length_app, flat6_len. lia.
Qed.
End lin3xw2_fold.

Module lin3xw2_wake.
(* A register on K1 (even residue) in front of a frozen word that wakes, with the first blank N - 3 a variable.
   small_life3, touch3: the word has so little room that the small register dies on the level it starts on, p - 1: it refreezes as fzB (p - 1) and the first blank is 3e + 17. This is the rung for a rest below 32 X^2, X = 4^PK, p = 2 PK + 2. *)
Import List lin3d14_kappa lin3s7_blk lin3c1_entry lin3e51_wake lin3e51_vb lin3s3_fdesc lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump
 lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb lin3e98_frz0
 lin3e93_frz lin3e136_gap lin3e136_frz lin3w58_life lin3w58_desc lin3xs8_lad.
Theorem small_life3 q P1 e r1 g : 2 <= q -> q + 1 <= P1 -> bandR q e ->
  r1 + clO q (2 * Lp q - 3) = e + 4 * q + 6 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO q (2 * Lp q - 3))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (repeat Tp (3 * e + 18)) (fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r)).
Proof.
  intros Hq HP (B1 & B2 & B3) Hr l K r.
  pose proof (Lp_ge5 q ltac:(lia)) as H5. destruct (Lp_mod4 q ltac:(lia)) as (a4 & E4).
  assert (HLP : 4 * Lp q + 1 <= Lp P1).
  { clear -HP. induction HP as [|P HP IH]; [replace (q + 1) with (S q) by lia; cbn [Lp]; lia|]. cbn [Lp]. lia. }
  pose proof (cwx_ub (S q)) as CX.
  assert (E0 : enc (phiO q (2 * Lp q - 3)) = regP [0] (blk q (Lp q - 4))).
  { unfold phiO. replace (2 * Lp q - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 3 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 3 - Lp q - 1) with (Lp q - 4) by lia. reflexivity. }
  assert (E1 : enc (phiO q (Lp q)) = regP [1] (blk q (Lp q - 1))).
  { unfold phiO. replace (Lp q =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite Nat.leb_refl. reflexivity. }
  pose proof (ew_blk q (Lp q - 4) ltac:(lia)) as W0. pose proof (ew_blk q (Lp q - 1) ltac:(lia)) as W1.
  pose proof (rl_regP [0] (blk q (Lp q - 4)) eq_refl) as C0. pose proof (rl_regP [1] (blk q (Lp q - 1)) eq_refl) as C1.
  rewrite blk_len in C0, C1. cbn [hc] in C0, C1.
  pose proof (cellsW_ub (blk q (Lp q - 1))) as U1. rewrite blk_len in U1.
  unfold clO in Hr. rewrite E0, C0 in Hr.
  set (w0 := blk q (Lp q - 4)) in *. set (w1 := blk q (Lp q - 1)) in *.
  set (Iv := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z).
  assert (P4 : (p4 (S q) = 3 * Z.of_nat (Lp q) + 1)%Z) by apply p4_Lp.
  assert (P4' : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; (first [clear - Hq; lia | clear; lia | lia])).
  assert (Eb : bres Iv = e mod 4).
  { unfold bres, Iv. pose proof (Nat.div_mod_eq e 4) as D. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as Dm. rewrite E4.
    replace (- (3 * Z.of_nat (4 * a4 + 1) - 7 - Z.of_nat e))%Z with (Z.of_nat (e mod 4) + (Z.of_nat (e / 4) + 1 - 3 * Z.of_nat a4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  assert (HB : bres Iv = 1 \/ bres Iv = 3) by (rewrite Eb; exact (bandR_res q e (conj B1 (conj B2 B3)))).
  pose proof (Nat.div_mod_eq e 4) as D4. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as M4.
  assert (EY : gfrz (S q) (-2 * Iv - 4 + 8 * p4 q - Z.of_nat (6 * Lp P1)) = gapYn q P1 e) by (unfold gfrz, gapYn, Iv; lia).
  destruct B2 as [B2|[B2 B2']].
  -
    assert (HR : Rep (KE, [0], q, Iv) w0 (N.of_nat r1)).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w0 in E; rewrite blk_len in E; cbn in E; (clear - E Hq;lia)|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. cbn [hv]. lia. }
    destruct (wake_refreezeR 0 q Iv w0 (N.of_nat r1) P1 g Hq ltac:(clear - H5 HP Hq U1 w1;lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B2 D4 E4 Eb H5 HB Iv;lia)) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B1 Eb H5 HB Iv P4 P4' U1 w1;lia))
                ltac:(clear - B1 B2 C0 D4 E4 Eb H5 HLP Hr Iv w0;lia) ltac:(unfold Iv; (clear - B1 E4 H5 P4 P4';lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - B1 B2 C0 CX D4 E4 Eb H5 HLP Hr Iv w0;lia)) l K 2 r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [0] w0 ltac:(discriminate) eq_refl) in QZ. unfold w0 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 18) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate. rewrite <- E0 in R. exact R.
  -
    set (F := FO q tE). assert (HF : famOK F) by (left; reflexivity).
    pose proof (usedF_eq F (2 * Lp q - 3) (Lp q - 3) HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as U.
    replace (2 * Lp q - 3 - (Lp q - 3)) with (Lp q) in U by lia.
    unfold cellsF, encF in U. cbn [F phiF fst snd tlen tc length] in U. rewrite E0, E1, C0, C1 in U.
    set (u := usedF F (2 * Lp q - 3) (Lp q - 3)) in *.
    assert (HR : Rep (KE, [1], q, Iv) w1 (N.of_nat (r1 - u))).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w1 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. replace (length w1) with q by (symmetry; apply blk_len). rewrite <- p4_eq, P4. cbn [hv]. (clear - B2 E4 H5 Hr P4 P4' U U1 W1 u w0 w1; lia). }
    destruct (phi_jump F (2 * Lp q - 3) (Lp q - 3) (r1 - u) (ls l K) 2 (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) HF ltac:(cbn [maxS F]; (clear - B2 B2' D4 E4 Eb H5 Hq Iv;lia)) ltac:(clear - B2 B2' D4 E4 Eb H5 Hq Iv;lia))
      as (t & _ & RJ).
    replace (2 * Lp q - 3 - (Lp q - 3)) with (Lp q) in RJ by (clear - B1 B2 B2' D4 E4 Eb H5 Hq Iv P4 P4' U U1 u w0 w1;lia). cbn [F phiF fst snd] in RJ. fold u in RJ.
    replace (u + (r1 - u)) with r1 in RJ by (clear - B2 E4 H5 Hr P4 P4' U U1 u w0 w1;lia). rewrite E1 in RJ.
    destruct (wake_refreezeR 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:((clear - H5 HP Hq; lia)) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B2' D4 E4 Eb H5 HB Iv P4 P4'; lia)) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B1 Eb H5 HB Hq Iv P4 P4' U1 w1; lia))
                ltac:((clear - B1 B2' C0 D4 E4 Eb H5 HLP Hr Iv U U1 u w0 w1; lia)) ltac:(unfold Iv; (clear - B1 E4 H5 P4 P4'; lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - B1 B2 B2' CX D4 E4 Eb H5 HLP Hr Iv w0; lia)) l K (3 * (Lp q - 3) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 18) by (unfold Iv in QZ; (clear - B2 D4 E4 Eb H5 HB Hr Iv P4 P4' QZ U U1 W1 u w0 w1;lia)). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
Section Rung1.
Variables (q P1 e g : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Hypothesis HP : q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO q (2 * Lp q - 2)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = e + 4 * q + 9.
Lemma life_walk3 D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(3 * e + 17) *> lend q P1 e g r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 q ltac:(lia)) as HL.
  destruct (conjO q (2 * Lp q - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp q - 2 - 1) with (2 * Lp q - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  pose proof (clO_le q (2 * Lp q - 3)) as BD. unfold clO in BD.
  assert (PB : 9 * q + 13 <= e).
  { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). lia. }
  set (r1 := g1 - c0). assert (EN : g1 = c0 + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  eapply evstep_trans; [exact (small_life3 q P1 e r1 g Hq HP HE ltac:(unfold clO, r1; lia) (base l m) (stk D) r)|].
  replace (3 * e + 18) with (S (3 * e + 17)) by lia.
  assert (HW : walk (stk D) (repeat Tp (S (3 * e + 17))) = Some (enc (inc_head D) ++ repeat Tp (3 * e + 17))).
  { cbn [repeat]. rewrite walk_stk by (try exact HD; reflexivity). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. rewrite <- (app_nil_r (repeat Tp (3 * e + 17))), rs_repP. cbn [rs]. apply evstep_refl.
Qed.
Lemma touch3 D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(3 * e + 17) *> lend q P1 e g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walk3 (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Rung1.
End lin3xw2_wake.

Module lin3xw2_kfold.
(* The ladder on the side K1 (odd turns), as a fold of both words, small register at any level w <= p - 1, both head digits, both step relations (StepB).
   With d = bneedG p - g1 the missing room: rung w holds for 2 LpN w <= d <= 8 LpN w up to O(w). For w = p - 1 (rest below 32 X^2) the refrozen word is met on KE at residue 0. *)
Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry
 lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold
 lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice
 lin3e683_rank lin3i03_meter lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core
 lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold lin3e51_blife lin3e51_vbf lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e107_frzv lin3e126_frz2 lin3e126_foldz
 lin3xw2_touch lin3xw2_wake lin3xw2_tail lin3xw2_fold.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA.
Definition fz2 (Hd : list nat) (q : nat) (Iv : Z) (X0 : N) : option sst :=
  match Hd with
  | [hd] => let m := (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q)%Z in
            if andb (andb (andb (Z.leb (Z.of_nat hd) 1) (Z.leb 0 (lval [hd] q Iv)))
                (Z.leb (m + 46) (4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd)))) (Z.leb (m + 43) (Z.of_N X0))
            then (if Z.leb 0 (4 * Iv + 2 - (m + 40)) then Some (KE, [0%nat], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z)
                  else if Z.ltb (4 * Iv + 2) (-5 * (Z.of_nat q + 1)) then Some (KE, [1%nat], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z) else None)
            else None
  | _ => let m := (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q)%Z in
         if andb (andb (andb (Z.leb 1 (Z.of_nat q)) (Z.leb 8 (lval [] q Iv)))
             (Z.leb (m + 18) (4 * lval [] q Iv))) (Z.leb (m + 15) (Z.of_N X0))
         then Some (KE, [], S q, (4 * Iv + 2 - (Z.of_N X0 - 3))%Z) else None
  end.
Definition vfk (s : sst) (X0 : N) : option sst :=
  match s with (K1, Hd, q, Iv) => if Nat.even (bres Iv) then fz2 Hd q Iv X0 else None | _ => None end.
Theorem vfk_first s X0 Y Far Beh obj Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) -> (forall r, obj r = fzV Y (Far r)) ->
  (forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
    cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N.to_nat X0 - 3) *> Beh r)) ->
  length Mo <= length Mb + 16 * N.to_nat X0 + 1000 -> 3 <= N.to_nat X0 -> vfk s X0 = Some s1 -> First s obj (length Mo) Beh (length Mb) s1.
Proof.
 intros EO EB EZ WT Bd N3 HV W G HR. split.
 { destruct s as [[[k Hd] q] Iv]. unfold vfk in HV. destruct k; try discriminate HV.
   destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate]. exact (lin3v07_cell.wake_step Hd q Iv X0 Y Far Beh obj Mo Mb s1 EO EB EZ WT CE HV W G HR). }
 { clear WT EO EB EZ. destruct s as [[[k Hd] q] Iv]. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   unfold vfk in HV. destruct k; try discriminate HV. destruct (Nat.even (bres Iv)); [|discriminate].
   pose proof (low_iv Hd q Iv HH) as LO. unfold fz2 in HV; cbv zeta in HV.
Local Opaque lval mk2Z.
brk HV; props; getS HV s1; fin2 HH q.
Local Transparent lval mk2Z.
}
Qed.
Definition kN (p w : nat) (g1 : N) : N := if Nat.eqb (S w) p then ladX p w g1 else (6 * LpN (p - 1))%N.
Definition kM (p w : nat) (g1 : N) : list N := if Nat.eqb (S w) p then [] else hsL w (p - 2 - w) ++ [ladX p w g1].
End lin3xw2_kfold.

Module lin3xw8b_two.
(* The refrozen word met on KE at residue 2 as a step of the register.
   vfrz2 is lin3w58_frzn.vfrzN with the residue 2 in place of 1, 3; the machine law is lin3e133_frzb.frozen_tE_g2_law_hd / _nil; the output is the same
   formula in Iv.  With lin3v07_zero / lin3xb8_zeron (residue 0) and vfrzN (residue 1, 3) the word is met at every residue. *)
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_val lin3e82_word
 lin3e51_wake lin3e51_wakef lin3e93_frz lin3e93_sweep List Arith NArith ZArith Bool lin3e107_cfold lin3e98_frz0 lin3v07_zero lin3e133_frzb
 lin3w58_frzn ListNotations.
Local Open Scope nat_scope.
Definition vfrz2 (s : sst) (p : nat) (g2 : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in
  match k with
  | KE => if (nchk p g2 && Nat.eqb (bres Iv) 2)%bool then
            match Hd with
            | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L)
                          && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 12 <=? 8 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 12 <=? room))%Z
                      then Some (KE, [], S q, -2 * Iv - 4 + 8 * p4 q - room)%Z else None
            | _ => let F := (-2 * Iv - 4 + 4 * p4 q)%Z in let cb := (4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 8)%Z in
                   if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 8 <=? 8 * p4 q) && (cb <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], q, F - room)%Z
                         else if (F <? -5 * qz)%Z then Some (KE, [1%nat], q, F - room)%Z else None)
                   else None
            end
          else None
  | _ => None
  end.
Theorem vfrz2_ok s p g2 s1 : vfrz2 s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - bnE p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - bnE p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrz2 in HV. destruct k; try discriminate.
  destruct (nchk p g2 && Nat.eqb (bres Iv) 2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
  destruct (nchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
  apply Nat.eqb_eq in CO. apply (frz_step 8 8 12 p (bnE p) g2 Hd q Iv s1 Hg2); [discriminate| | |exact HV|exact HR]; rewrite CO; intros g; intros.
  - apply (frozen_tE_g2_law_nil p Hp _ g HN); assumption.
  - apply (frozen_tE_g2_law_hd p Hp _ g HN); assumption.
Qed.
End lin3xw8b_two.
