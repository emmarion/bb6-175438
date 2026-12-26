From Coq Require Import List Lia NArith ZArith.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3m2_ahalf lin3e17_ret lin3f27_link.
From L3 Require Import lin3e77_real lin3f10_guard lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg.
From L3 Require Import lin3k_phi.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e723_word lin3e39_sz lin3e93_sweep.
From L3 Require lin3xi3_marg lin3xi3_band lin3w59_bridge lin3xu3_back.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
(* lin3xu3_coll: CASE III of the reading behind the shorter child, main register only (pinch, fold, line; StepM): the older frozen word stands behind and the rest g1 of the fee does NOT hold the frozen child word.
   The train that wakes the child word collides with the older one (lin3xi3 at p = 2P+2).  Exit as in case II.  Range: g1 = 3 mod 4 in 1..63 or 65..127 squares of the scale (coll_of_rest). *)
Definition collRest P (g1:N) : Prop := (g1 mod 4=3)%N /\ ((p4 (2*P)<=Z.of_N g1<=63*p4 (2*P))%Z \/ (65*p4 (2*P)<=Z.of_N g1<=127*p4 (2*P))%Z).
Theorem read_collide mg P C0 G g1 gf q s : 129<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) -> lin3xu3_num.marksOK P C0 G -> collRest P g1 ->
 priceB P gf -> residueB P gf=3 -> Pnx P+36<=q -> q+4*P+13<=limit P -> lin3xu3_core.frontX 1 mg P q s ->
 exists obj len e,StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+4*P+13) 3 e /\
  forall T,den (trailRuns [C0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=obj (den T 0inf).
Proof.
 intros L D4 Ch R0 R1 Mk (M3 & Bd) Pb Rb Q Lim H. set (C:=Pnx P) in *. set (p:=2*P+2) in *.
 destruct (lin3xu3_core.two_marks 1 mg P C0 G q s L R0 R1 Mk Q Lim H) as (l1 & b & S1 & H2). fold C in H2.
 assert (CB:lin3xi3_cell.collB p g1=true).
 { pose proof (lin3xi3_band.coll_of_rest P (N.to_nat g1) ltac:(lia)) as F. rewrite N2Nat.id in F. rewrite <-(N_nat_Z g1) in Bd. apply F;[|exact Bd].
   apply Nat2N.inj. rewrite Nat2N.inj_mod,N2Nat.id. exact M3. }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 assert (Cost:forall j,j<=4*P+10 -> (BQ (q+j)<=p4 P)%Z) by (intros j J;apply small_cost;[lia|unfold limit in Lim;lia]).
 destruct (full_cost P gf ltac:(lia) D4 Pb Rb) as (J & W & Z0).
 pose proof (lin3w59_bridge.bnE_bneed (2*P+3) gf (bchk_fz _ _ (child_length _ Ch) ltac:(lia) J)) as Eb. rewrite <-Eb in J,W,Z0.
 destruct (lin3xi3_cell.collB_ok p g1 CB) as (_ & (B1 & B2 & _) & Eg).
 pose proof (lin3e98_frz0.frz_room0 p) as Fr. pose proof (LpN_eq p) as EL. pose proof (LpN_eq (p+1)) as EL1.
 assert (E4:Lp (p+1)=4*Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
 assert (Lx:(3*Z.of_nat (Lp p)+1=64*p4 (2*P))%Z).
 { rewrite <-lin3e136_gap.p4_Lp. replace (S p) with (S (S (S (2*P)))) by (unfold p;lia). rewrite !lin3e105_skel.p4S'. lia. }
 assert (Pp:(16*Z.of_nat P+4096<=p4 P)%Z).
 { pose proof (lin3e123_tg.pow4_grow P ltac:(lia)) as Gw. change (2^43)%Z with 8796093022208%Z in Gw.
   assert (Gz:((Z.of_nat P+2)*1<=(Z.of_nat P+2)^4)%Z).
   { replace ((Z.of_nat P+2)^4)%Z with ((Z.of_nat P+2)*((Z.of_nat P+2)*(Z.of_nat P+2)*(Z.of_nat P+2)))%Z by ring.
     apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
   lia. }
 assert (Xx:(p4 P*4096<=p4 (2*P))%Z).
 { replace (p4 (2*P)) with (p4 P*p4 P)%Z by (rewrite !p4_eq,<-Z.pow_add_r by lia;f_equal;lia). pose proof (p4_nonneg P). apply Z.mul_le_mono_nonneg_l;lia. }
 assert (Ub:(p4 (2*P)-Z.of_nat (4*p+12)<=Z.of_N (lin3xi3_cell.collE p g1)<=129*p4 (2*P))%Z).
 { unfold lin3v07_zero.bnE in Eg. revert Eg B1 B2. generalize (lin3xi3_cell.collE p g1). intros. lia. }
 destruct (lin3xi3_marg.coll_word (mg+1) C p (q+2) b g1 gf R1 ltac:(unfold C,Pnx;lia) ltac:(unfold p,C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia) ltac:(unfold p;lia) CB
   ltac:(replace (p+1) with (2*P+3) by (unfold p;lia);exact J)
   ltac:(pose proof (Cost 2 ltac:(lia));unfold lin3xi3_cell.collX;lia)
   ltac:(pose proof (Cost 3 ltac:(lia));replace (S (q+2)) with (q+3) by lia;lia)
   ltac:(pose proof (Cost (p+3) ltac:(unfold p;lia));replace (S (q+2)+p) with (q+(p+3)) by lia;unfold lin3xi3_cell.collR;lia)
   ltac:(replace (S (q+2)+p+2+(p+1)) with (q+(4*P+10)) by (unfold p;lia);pose proof (Cost (4*P+10) ltac:(lia));replace (p+1) with (2*P+3) by (unfold p;lia);pose proof (lin3x11_debris.p4_mono P (2*P+3) ltac:(lia));unfold C;lia)
   ltac:(replace (q+2) with (S (S q)) by lia;exact H2)) as (a & V & Ma).
 do 2 eexists. exists a. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 (lin3xi3_cell.coll_motion _ _ _ _ _ V))|]. split.
 - replace (q+4*P+13) with (q+2+2*p+7) by (unfold p;lia). replace (p+1) with (2*P+3) in Ma by (unfold p;lia).  rewrite Z0 in Ma. exact Ma.
 - intro T. rewrite trailRuns_den,sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
   cbn [den]. rewrite frozen_rear. unfold lin3w58_tight.tightO,lin3e222_pair.olderGap. replace (p+1) with (2*P+3) by (unfold p;lia). reflexivity.
Qed.
(* stated on the tape form of the shorter child *)
Theorem back_collide mg P x g gf q s : lin3xu3_back.backP P x -> rOK mg -> rOK (mg+1) -> Pnx P+36<=q -> q+4*P+13<=limit P ->
 (let '(n,T,v):=lin3e775_law.priceSeek P x in collRest P (Z.to_N (Z.of_N g-4-lin3e775_walk.shortCost (P+(P-n)) n T))) ->
 priceB P gf -> residueB P gf=3 -> lin3xu3_core.frontX 1 mg P q s ->
 exists obj len e,StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+4*P+13) 3 e /\
  forall T,den (lin3e775_slot.shortBack P x g (runsB P (Some gf) T)) 0inf=obj (den T 0inf).
Proof.
 intros (R & Ch & M4 & (X3 & X0 & Lo) & Hi & St) R0 R1 Q Lim Rs Pb Rb F.
 unfold lin3e775_slot.shortBack. destruct (lin3e775_law.priceSeek P x) as [[n T] v] eqn:Sk.
 destruct (lin3xu3_num.back_marks P x n T v R Ch M4 X3 X0 Lo Hi Sk St) as (Mk & _).
 exact (read_collide mg P _ _ _ gf q s ltac:(pose proof (proj1 R);lia) M4 Ch R0 R1 Mk Rs Pb Rb Q Lim F).
Qed.
