From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3d28_dd lin3d31_child lin3e0_fastphi lin3e105_skel lin3e108_l1 lin3e108_l1s lin3e111_int lin3e111_marg lin3e12_ret lin3e17_val lin3e20_zone lin3e331_unit lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e709_body lin3e709_render lin3e709_stage lin3e709_walk lin3e714_reserve lin3e93_sweep lin3f10_body lin3f10_cycle lin3f10_guard lin3f10_stage lin3f13_dead lin3h96_walk lin3i03_meter lin3v21_tight.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3f79_base lin3f11_walk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3d28_dd lin3e12_ret lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3f11_walk.
From L3 Require lin3v21_three lin3e111_marg lin3f14_child lin3f14_frozen lin3v16_word lin3e51_sweepv lin3f79_base lin3e105_skel.
From L3 Require Import lin3e37_lean lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3xt6_core.
From L3 Require lin3xu4_word lin3v07_zero lin3v07_marg lin3xb8_zeron lin3xh4_ssite lin3x04_pass lin3i39_walk lin3f11_walk lin3i03_walk lin3x04_series lin3e126_foldz lin3e82_word lin3f12_gap lin3m2_ahalf lin3e77_real lin3e105_skel.
(* lin3xu4_walk: ROUTE-FREE.  The register's pass over a trail with a WHOLE head (lin3f11_walk.seriesW) behind which stand a hidden token v, the short child's gap g (g mod 4 = 0) and the frozen word:
   the stop MergeTwo with the shorter child.  x = the head digit (1 pinch, fold, line; 0 child), f = the side it starts on.
   Merged here: lin3i03_walk.series_walkR (StepM), lin3x04_series.series_walkT (StepOKL); lin3xh4_strail.short_trailO2 (line), its pinch and fold copies, and the child's lin3x48 / lin3xb8 middles. *)
Local Notation rN := lin3e105_skel.rN.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bchkG := lin3e126_foldz.bchkG.
Local Notation margin := lin3e714_reserve.margin.
Local Notation limit := lin3e714_train.limit.
Local Notation leavingM := lin3f11_walk.leavingM.
Local Notation seriesW := lin3f11_walk.seriesW.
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
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & xs & obj & len & L & U & W0 & B & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|].
   split;[exact U|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
(* the hidden token and the gap, then the frozen word, from either side; the exit is K1, head 1-x, size one more when the last turn is odd *)
Theorem word_walk r k x f w0 t u n v os g rest d0 : let p:=2*PK k+2 in
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 -> lin3xh4_ssite.wordPrice k rest ->
 phaseX r k x f w0 d0 ->
 exists q obj len e,StepB d0 obj len e /\ q+t=w0+u*(PK k+3)+n+p+3+(if lastSide f u then 0 else 1) /\
  margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (2*PK k+3) *> [S0]^^rest *> den Rr 0inf -> den (runsL k os (trailRuns [g] R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros p X01 Xf R0 R1 K Ser (U4 & Ub) (N1 & Tb) T8 (W0l & W0h) Bv Bg Res Wp D0.
 unfold lin3xh4_ssite.wordPrice in Wp. cbv zeta in Wp. fold p in Wp. set (cr:=N.of_nat rest) in *.
 destruct Wp as (Bc & (Clo & Chi) & C3 & Oc & (Olo & Ohi) & O3).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 pose proof (offY_le x f u) as O2.
 destruct (series_walkY r k v n _ u _ x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w1 & xs & obj & len & Step & Lv & W1 & Bx & W0 & Eq).
 set (b:=lastSide f u) in *.
 assert (Ob:offY x f u=if b then 2-x else 1-x).
 { destruct x as [|[|x]];[|reflexivity|exfalso;clear -X01;lia]. pose proof (Xf eq_refl) as Ef. unfold b,lastSide. rewrite Ef. cbn [offY]. unfold offM. destruct (Nat.even u);reflexivity. }
 rewrite Ob in W0. clear O2.
 assert (Bx2:Forall (broad k) (xs++[v])) by (apply Forall_app;split;[exact Bx|constructor;[exact Bv|constructor]]).
 assert (Lx:length (xs++[v])=length xs+1) by (rewrite length_app;reflexivity).
 pose proof (compare_p4 (PK k) (upperP k) ltac:(lia)) as Up.
 pose proof (lin3f14_child.lift_ok r (upperP k) w1 R0 ltac:(lia)) as Lf.
 set (qe:=w1+(length xs+1)+(if b then 0 else 1)-(if b then 1-x else 0)) in *.
 assert (Qe:qe+t=w0+u*(PK k+3)+n+1+(if b then 0 else 1-x)) by (unfold qe;clear -W0 W1 X01 Mu4 W0l;destruct b;lia).
 assert (Ent:exists e1,vtrain d1 ((xs++[v])++[g])=Some e1 /\
   (if b then margin (r+1) (p4 (upperP k)) K1 (1-x) qe 0 e1 else margin (r+1) (p4 (upperP k)) KE x qe 0 e1)).
 { destruct x as [|[|x]];[| |exfalso;clear -X01;lia];cbn [leavingX] in Lv.
   - destruct (lin3x04_pass.gap_entryM r k b w1 (xs++[v]) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3f12_gap.resM b (xs++[v]) g=0) by (unfold lin3f12_gap.resM;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. destruct b;[replace (w1+(length xs+1)+0-(1-0)) with (w1+(length xs+1)-1) by (clear;lia)|rewrite Nat.sub_0_r];exact Me.
   - destruct (lin3i39_walk.gap_entryR r k b w1 (xs++[v]) g (p4 (upperP k)) d1 R0 R1 K ltac:(clear -W1 Mu4 Big PKe W0l;lia) ltac:(rewrite Lx;clear -W0 Mu Mv Cl Sq W0h Tb PKe;destruct b;lia) Bx2 Up Lf Bg Lv) as (e1 & V4 & Me).
     exists e1. split;[exact V4|]. rewrite Lx in Me.
     assert (Rs:lin3i39_walk.resE b (xs++[v]) g=0) by (unfold lin3i39_walk.resE;destruct b;[destruct xs|];exact Res). rewrite Rs in Me.
     unfold qe. unfold lin3i39_walk.entryR in Me. destruct b;[replace (w1+(length xs+1)+0-(1-1)) with (w1+(length xs+1)+0) by (clear;lia)|rewrite Nat.sub_0_r];exact Me. }
 destruct Ent as (e1 & V4 & Me).
 assert (Eb:qe+t<=w0+u*(PK k+3)+n+2) by (rewrite Qe;destruct b;clear -X01;lia).
 assert (Lim:qe+p+1<=limit (upperP k)).
 { unfold limit. rewrite Nat.pow_2_r,UPe. unfold p. clear -Eb Mu Mv Tb Sq W0h PKe. rewrite PKe in *. nia. }
 assert (Qc:qe+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. clear -Eb Mu Mv Tb Sq W0h PKe. rewrite PKe in *. nia. }
 assert (Q66:66<=qe) by (clear -Qe Mu4 PKe Big W0l T8 N1;lia).
 assert (Bq:forall y,y<=qe+p+1 -> (lin3e111_marg.BQ y<=p4 (P0K k))%Z).
 { intros y Hy. exact (small_cost (P0K k) y ltac:(lia) ltac:(lia)). }
 pose proof (Bq qe ltac:(lia)) as V0. pose proof (Bq (qe+p) ltac:(lia)) as V1. pose proof (Bq (qe+p+1) ltac:(lia)) as V2.
 pose proof (compare_p4 (P0K k) (p-1) ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 (p-1) (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp2.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu2.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(lia)) as C0u.
 pose proof (LpN_Z (p-1)) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (LpN_Z p) as Lz2. rewrite <-p4_eq,fourS in Lz2.
 assert (W:exists len2 e q,StepB e1 (fun s=>lin3e51_wakef.fzB p ([S0]^^(N.to_nat cr) *> s)) len2 e /\ q=qe+p+2+(if b then 0 else x) /\ margin (r+1) (p4 (upperP k)) K1 (1-x) q 3 e).
 { destruct b.
   - destruct (lin3v07_marg.short_word (r+1) (upperP k) p (1-x) qe 0 e1 cr R1 ltac:(lia) ltac:(unfold p;lia) Q66 Lim
       ltac:(lia) ltac:(lia) Bc ltac:(lia) (or_introl eq_refl) Me) as (e & E & Mf). rewrite C3 in Mf.
     do 3 eexists. split;[exact (lin3xu4_word.shortB _ _ _ _ E)|]. split;[reflexivity|]. rewrite Nat.add_0_r. exact Mf.
   - destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
     + destruct (lin3xb8_zeron.zeroN_word (r+1) (upperP k) p qe e1 cr R1 ltac:(lia) ltac:(unfold p;lia) ltac:(lia) ltac:(lia)
         ltac:(lia) ltac:(lia) Oc ltac:(lia) Me) as (e & E & Mf). rewrite O3 in Mf.
       do 3 eexists. split;[exact (lin3xu4_word.zeroNB _ _ _ _ E)|]. split;[reflexivity|]. rewrite Nat.add_0_r. exact Mf.
     + destruct (lin3v07_zero.zero_word (r+1) (upperP k) p qe e1 cr R1 ltac:(lia) ltac:(unfold p;lia) Q66 Lim
         ltac:(lia) ltac:(lia) Oc ltac:(lia) Me) as (e & E & Mf). rewrite O3 in Mf.
       do 3 eexists. split;[exact (lin3xu4_word.zeroB _ _ _ _ E)|]. split;[reflexivity|]. replace (qe+p+2+1) with (qe+p+3) by (clear;lia). exact Mf. }
 destruct W as (len2 & e & q & Wd & Eqq & Mf).
 exists q. do 2 eexists. exists e. split;[exact (StepB_trans _ _ _ _ _ _ _ Step (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V4) Wd))|].
 split;[clear -Eqq Qe X01;destruct b;lia|]. split;[exact Mf|].
 intros R Rr HR. cbv beta.
 assert (HF:den R 0inf=lin3e51_wakef.fzB p ([S0]^^(N.to_nat cr) *> den Rr 0inf)).
 { rewrite HR. unfold cr. rewrite Nat2N.id. replace (2*PK k+3) with (S p) by (unfold p;lia).
   apply lin3e77_real.WOv_fzB. unfold p. lia. }
 rewrite <-HF,(Eq (trailRuns [g] R)),trailRuns_den,markers.
 rewrite (map_app N.to_nat (xs++[v]) [g]),lin3d31_child.trainR_app. reflexivity.
Qed.
