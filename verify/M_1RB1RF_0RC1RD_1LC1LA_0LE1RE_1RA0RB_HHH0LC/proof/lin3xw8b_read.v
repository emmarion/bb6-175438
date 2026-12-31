From L3 Require Import h95_to_xx3_read b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e17_to_e54_endl e122_to_i44_rear e35_to_e702_origin
 e478_to_e478_gen e724_to_xv5_poly e77_to_e98_inst exi_to_xx3_fit f80_to_xv9_deep v07_to_xw2_touch w58_to_xw2_room xw8_to_xx5_room e556_to_i44_tape
 e112_to_e216_room e134_to_i06_rear.
From L3 Require lin3e131_frzt1.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3b1_jump lin3e17_ret lin3e93_sweep lin3e105_skel.
Import lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e17_ret lin3e20_zone lin3e77_real lin3e93_sweep lin3e105_skel lin3e714_train lin3e105_skel
 lin3e131_frzt1 lin3v23_word lin3i03_meter lin3xw8_marg.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma six_half P w : N.to_nat 512<=P -> P/2<=w -> (p4 (P/2)<=Z.of_N (6*LpN w))%Z.
Proof.
 intros L W. pose proof (lin3e35_hcr.pow4_L w) as E. rewrite <-p4_eq,lin3e93_sweep.fourS in E.
 pose proof (lin3e216_room.compare_p4 (P/2) w W) as M2. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (big_price w ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)). lia.
Qed.

Import lin3xw8b_num lin3f27_link lin3ya4_miss1.
Local Opaque thinF.
(* Behind the markers both readers do the same: the short word, directly or from the exceptional rung,
   and then the older word, if there is one. *)
Theorem word_read (b:bool) x mg P f p g r v w s : let n:=p+(if b then 2 else 3)+wordWidth F1 P v in
 x<=1 -> (1<=mg)%Z -> lin3xx3_fit.floorOK P f -> f<=p<=2*P+2 ->
 match v with None=>r=3 | Some sv=>(r=1 \/ r=3) /\ paid FromOdd P sv 3 end ->
 room_side b P p g r \/ p=2*P+2 /\ v<>None /\ rungB b P g -> w+n+1<=limit P ->
 frontAt x mg (p4 (Pnx P)) (if b then F1 else FE) w 0 s ->
 exists o l e,StepM s o l e /\ frontAt x mg (p4 (Pnx P)) (wordFront F1 v) (w+n) 3 e /\
  forall T,den (sRuns (WOv (S p))++(S0,g)::runsB P v T) 0inf=o (den T 0inf).
Proof.
 intros n X R Fo Pp Old Ready Q M;pose proof (proj1 Fo) as L;pose proof (proj1 (proj2 Fo)) as F6. destruct Ready as [Fit|(Ep & Wn & Rung)].
 - destruct (lin3xx3_fit.direct_word b x mg P f p g r w s X R Fo (proj1 Pp) ltac:(unfold Pnx;lia) Fit ltac:(unfold n in Q;destruct b;lia) M) as (d & S1 & D).
   assert (View:forall T,den (sRuns (WOv (S p))++(S0,g)::T) 0inf=lin3e51_wakef.fzB p ([S0]^^(N.to_nat g) *> den T 0inf)) by (intro T;rewrite sRuns_den,WOv_fzB by lia;reflexivity).
   destruct v as [sv|].
   + destruct Old as (Rr & Paid).
     destruct (older_word F1 x mg mg P (Pnx P) (w+p+if b then 2 else 3) r d sv 3 X R R ltac:(lia) ltac:(unfold Pnx;lia)
       ltac:(unfold n in Q;cbn [wordWidth lag] in *;lia) ltac:(tauto) Paid (fun _ _ _ _ _ H=>H) D) as (e & E & Out).
     do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 E)|]. split;[|intro T;rewrite View,lin3h97_link.frozen_view;reflexivity].
     unfold n. rewrite !Nat.add_assoc. exact Out.
   + subst r. do 2 eexists. exists d. split;[exact S1|]. split;[unfold n;cbn [wordWidth];rewrite Nat.add_0_r,Nat.add_assoc;exact D|exact View].
 - destruct v as [sv|];[|contradiction]. destruct Old as (_ & Cg & W & Z0). destruct Rung as (j & Wh & CB & Eb). rewrite <-Ep in CB,Eb.
   change (debit FromOdd (2*P+3)) with (lin3e51_wakef.bneed (2*P+3)) in *. replace (2*P+3) with (p+1) in * by lia.
   pose proof (lin3w59_bridge.bnE_bneed (p+1) sv Cg) as E. destruct Cg as (_ & _ & J & _). rewrite <-E in J,W,Z0.
   pose proof (F_half P L) as F. pose proof (low_F P 0 ltac:(lia)) as (K & _). pose proof (Nat.Div0.mul_div_le P 2).
   pose proof (six_half P (p-1) L ltac:(lia)). pose proof (lin3e216_room.compare_p4 (P/2) (p+1) ltac:(lia)).
   destruct (ladder_step b (thinF P) mg (Pnx P) p j x w s g sv X R
     ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) CB J ltac:(intros i Hi;apply cost_F;unfold n in Q;cbn [wordWidth] in Q;unfold wordGrowth in Q;clear - Hi Q Ep;destruct b;lia) ltac:(lia) ltac:(lia) Eb ltac:(lia) M)
     as (a & S2 & Out). rewrite Z0 in Out.
   do 2 eexists. exists a. split;[exact S2|]. split.
   + replace (w+n) with (w+lin3xw2_room.topB b p+p+6) by (clear - Ep;unfold n,lin3xw2_room.topB;cbn [wordWidth];unfold wordGrowth;destruct b;lia). exact Out.
   + intro T. rewrite sRuns_den,WOv_fzB by lia. cbn [den]. rewrite lin3h97_link.frozen_view. unfold lin3xs8_ladfold.ladO.
     replace (p+1) with (2*P+3) by lia. reflexivity.
Qed.

(* What a fallen register leaves is markers and then a word: a row reads it by one law, at any number of markers.
   The rest behind the word pays for it, or it stands on a rung and an older word follows. *)
Theorem word_behind fr x P f m0 ms p G g r w :
 x<=1 -> lin3xx3_fit.floorOK P f -> Forall (lin3xx3_fit.fitF P f) (m0::ms) -> lin3xx3_fit.fitF P f G -> rN G=0 ->
 f<=p -> p+length (m0::ms)=2*P+3 -> lin3xt2_read.wordAt P r w ->
 (forall b,room_side b P p g r \/ p=2*P+2 /\ w<>None /\ rungB b P g) ->
 lin3xu3_core.readFrom (P+3) (4*P+13) (4*P+13) x P fr (wordFront F1 w)
  (fun T=>trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g)::runsB P w T)).
Proof.
 intros X Fo All Hg G0 Ph Sum W Ready q s Q Lim H. pose proof (proj1 Fo) as L.
 destruct (lin3xx3_fit.marks_unit fr x P (p4 f) ((m0::ms)++[G]) 0 X ltac:(lia) (fun y=>lin3xx3_fit.cost_f _ _ y Fo) ltac:(discriminate)
   (proj2 (Forall_app _ _ _) (conj All (Forall_cons _ Hg (Forall_nil _)))) ltac:(intro;rewrite lin3e714_step.endRes_snoc;exact G0) q s Q
   ltac:(rewrite length_app;cbn [length] in *;lia) H) as (o1 & l1 & u & S1 & M1 & A). rewrite length_app in M1.
 assert (Side:exists b:bool,settled fr=if b then F1 else FE) by (destruct fr;[exists false|exists true|exists false];reflexivity). destruct Side as (b & Eb). rewrite Eb in M1.
 destruct (word_read b x (Z.of_nat (Pnx P)) P f p g r w (q+(length (m0::ms)+length [G])) u X ltac:(unfold Pnx;lia) Fo ltac:(cbn [length] in *;lia)
   ltac:(destruct w as [gf|];[destruct W as (-> & Pb & Ch & Rb);split;[left;reflexivity|]|exact W];
     pose proof (price_paid FromOdd P gf ltac:(lia) Ch Pb ltac:(discriminate)) as Paid;rewrite Rb in Paid;exact Paid)
   (Ready b) ltac:(cbn [length] in *;destruct b,w;cbn [wordWidth];unfold wordGrowth;lia) M1) as (o2 & l2 & e & S2 & E & D).
 do 2 eexists. exists e. eexists. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split;[exact (ex_intro _ 3 (conj (fun _=>eq_refl) E))|].
 split;[cbn [length] in *;destruct b,w;cbn [wordWidth];unfold wordGrowth;lia|]. intro T. rewrite A,<-D. reflexivity.
Qed.
