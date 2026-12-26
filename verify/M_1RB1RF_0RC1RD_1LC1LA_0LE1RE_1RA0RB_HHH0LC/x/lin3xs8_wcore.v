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
From L3 Require lin3f12_gap lin3i39_walk lin3x04_pass lin3xt6_core lin3e9_inv.
From L3 Require Import lin3xt6_core.
Local Open Scope nat_scope.
(* lin3xs8_wcore: REGISTER ONLY, no route, no level, no base.  The register's pass over a trail whose last gap is a WIDE one (lin3f11_walk.seriesW: the lifted and the full MergeFour stop), and that gap itself,
   for both head digits x (1 pinch, fold, line; 0 child) and both step relations (StepB).  Merged from lin3i03_walk.series_walkR, lin3x04_series.series_walkT, lin3i39_walk.gap_entryR, lin3x04_pass.gap_entryM.
   Not a statement that the machine never halts. *)
Definition leaveX r k (x:nat) (f:bool) q := if f then snugR r k KV x q 1 else snugR r k KE x q 1.
Definition tipX (x:nat) (f:bool) := match x with 0 => 3 | _ => tip f end.
Definition endX (x:nat) (f:bool) u := match x with 0 => offM f u | _ => if lastSide f u then 1 else 0 end.
Definition entryX r Y (x:nat) (b:bool) q c := if b then lin3e714_reserve.margin r Y K1 (1-x) q c else lin3e714_reserve.margin r Y KE x q c.
Lemma word_readX r k G n m o x f q s : x<=1 -> rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 emitted k G n m o -> phaseX r k x f q s -> exists d,lin3e93_sweep.vobj s (view k o)=Some d /\ leaveX r k x f (q+length (core k o)+tipX x f) d.
Proof.
 intros X R K Q C D F. destruct x as [|[|x]];[| |exfalso;clear -X;lia].
 - assert (F1:phaseM r k f q s) by (destruct f;exact F). destruct (word_readM r k G n m o f q s R K Q C D F1) as (d & E & A). exists d. split;[exact E|]. destruct f;exact A.
 - assert (F1:phase_r r k f q s) by (destruct f;exact F). destruct (word_read_r r k G n m o f q s R K Q C D F1) as (d & E & A). exists d. split;[exact E|]. destruct f;exact A.
Qed.
Lemma endX_step x f u : 1<=u -> endX x f (S u)+2=endX x (negb f) u+gainX x f.
Proof. intro U. destruct x;cbn [endX gainX];[exact (offM_step f u U)|]. rewrite nextSide. reflexivity. Qed.
Theorem wide_walkX r k G n t u os x : x<=1 -> rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offX x f u<=lin3e707_train.ceiling k+t -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepB s obj len d /\ leaveX r k x b w d /\ q+u*(PK k+3)<=w+1 /\ Forall (broad k) xs /\
  w+length xs+1+t=q+u*(PK k+3)+n+endX x f u /\
  (forall R,den (runsL k os R) 0inf=obj (lin3e9_inv.trailR (xs++[G]) (den R 0inf))).
Proof.
 intros X01 R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. rewrite offX_one in C.
   destruct (word_readX r k G n m o x f q s X01 R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (Tp:tipX x f=2+endX x f 1) by (destruct x;cbn [tipX endX];[reflexivity|unfold tip,lastSide;destruct f;reflexivity]).
   assert (T1:endX x f 1<=1) by (destruct x;cbn [endX];[unfold offM;cbn;lia|destruct (lastSide f 1);lia]).
   exists a,(q+length (core k o)+tipX x f),xs,(wordSide k o),(lin3e107_cfold.olen [view k o]).
   split;[exact (wordB _ _ _ _ E)|]. split;[exact A|]. split;[lia|]. split;[exact B|]. split;[lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (endX_step x f u U1) as OS. pose proof (offX_step x f u U1) as OF.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;lia|lia]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A) as (e & w & xs & obj & len & L & Uu & W0 & B & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|]. split;[exact Uu|]. split;[unfold q1 in W0;lia|]. split;[exact B|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma wide_gapX r k x b w xs g Y s : x<=1 -> rOK r -> rOK (r+1) -> 3<=k -> 66<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (r*(r+1)*(256*Y)<=2*p4 w)%Z -> (p4 (P0K k)<=Z.of_N g<=64*Y)%Z -> leaveX r k x b w s ->
 exists d c,vtrain s (xs++[g])=Some d /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  entryX (r+1) Y x b (w+length xs+x-(if b then 1 else 0)+(if b then 0 else 1-x)) c d.
Proof.
 intros X01 R0 R1 K Q C Bx Yp Lf Gl L.
 assert (Cc:forall c,c=lin3f12_gap.resM b xs g -> c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2).
 { intros c ->. unfold lin3f12_gap.resM. destruct b;[destruct xs|];auto. }
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
 - destruct (lin3x04_pass.gap_entryM r k b w xs g Y s R0 R1 K Q C Bx Yp Lf Gl ltac:(destruct b;exact L)) as (d & V & M).
   exists d,(lin3f12_gap.resM b xs g). split;[exact V|]. split;[exact (Cc _ eq_refl)|]. unfold entryX. cbn [Nat.sub].
   destruct b;[replace (w+length xs+0-1+0) with (w+length xs-1) by lia|replace (w+length xs+0-0+1) with (w+length xs+1) by lia];exact M.
 - destruct (lin3i39_walk.gap_entryR r k b w xs g Y s R0 R1 K ltac:(lia) C Bx Yp Lf Gl ltac:(destruct b;exact L)) as (d & V & M).
   exists d,(lin3f12_gap.resM b xs g). split;[exact V|]. split;[exact (Cc _ eq_refl)|]. unfold entryX. cbn [Nat.sub].
   destruct b;[replace (w+length xs+1-1+0) with (w+length xs+0) by lia|replace (w+length xs+1-0+0) with (w+length xs+1) by lia];exact M.
Qed.
(* the whole pass: any side the register starts on, any head digit; it leaves on side b = the parity of the turns, wide gap read *)
Theorem wide_readX r k x f w0 t u n g os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> rOK (r+1) -> 3<=k -> seriesW k g n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepB d0 obj len e /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  entryX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) c e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 Xf R0 R1 K Ser (U4 & Ub) Nb T8 (W0l & W0h) Gl D0 b.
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
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;lia|lia]).
 destruct (wide_walkX r k g n t u os x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w & xs & obj & len & Step & Lv & Wl & Bx & I & Eq).
 fold b in Lv.
 assert (Ob:endX x f u=match x with 0 => if b then 2 else 1 | _ => if b then 1 else 0 end).
 { destruct x;cbn [endX];[|reflexivity]. unfold b,lastSide. rewrite (Xf eq_refl). unfold offM. destruct (Nat.even u);reflexivity. }
 rewrite Ob in I.
 assert (E2:match x with 0 => if b then 2 else 1 | _ => if b then 1 else 0 end<=2) by (destruct x,b;lia).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;lia).
 destruct (wide_gapX r k x b w xs g (p4 (upperP k)) d1 X01 R0 R1 K ltac:(lia) ltac:(lia) Bx Up (lin3f14_child.lift_ok r (upperP k) w R0 ltac:(lia)) Gl Lv) as (e & c & V & Cc & M).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (trainB _ _ _ V)) as Run.
 exists c. do 2 eexists. exists e. split;[exact Run|]. split;[exact Cc|]. split;[|intro R;rewrite (Eq R),markers;reflexivity].
 replace (w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) with (w+length xs+x-(if b then 1 else 0)+(if b then 0 else 1-x));[exact M|].
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;lia.
Qed.
