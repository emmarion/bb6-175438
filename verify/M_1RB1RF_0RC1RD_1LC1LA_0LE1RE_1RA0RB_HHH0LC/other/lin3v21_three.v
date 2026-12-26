From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Definition leanHead n h t : Prop :=
 let m:=S n in let k:=level n in let v:=turnsLeft m h-1 in
 t<firstCount k (tailOffset m) (tailSeed m) v+2 /\ firstTag k (tailOffset m) (tailSeed m) v<>None.
Theorem three_series_lean n q g :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3v09_site.roomGuard n q lin3e787_stop.CrossThree ->
 leanHead n h t ->
 (L6K k<=g)%N ->
 (seriesT k (leanGap k (i0K k+(a-2)) t g) t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
  (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros ka m t h a u Room Room2 Stop Guard Lh Pay.
 unfold lin3v09_site.roomGuard in Guard. cbv zeta in Guard. fold ka in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia). fold t a in Guard.
 unfold leanHead in Lh. cbv zeta in Lh. fold m ka u in Lh.
 unfold lin3f01_trail.headFits in Guard. cbv zeta in Guard. fold m ka u in Guard.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,I0,E,J.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 destruct (index_facts ka k 2 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 change (k+2) with h in A4,Xa,Ei. fold a in A4,Xa,Ei.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ii:i=j+2) by lia.
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q).
 { rewrite J. exact (lin3e699_guard.meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i' c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 change (S (2+d)) with (2+S d) in B0.
 pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 pose proof (lin3e134_tok.Yq_pos ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as Yp.
 rewrite <-Ii in A0,A1. change (S d) with t in A0,B0.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (Low:(160*1021*lin3e699_pin.measured ka q<2^pK ka<=5*256*1021*lin3e699_pin.measured ka q)%Z).
 { unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i0K ka+a+2*u+leftCount m)
   by (unfold firstIndex,origin in Xa;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (T1:1<=t) by (unfold t;lia).
 split;[|split;[exact Up|split;[unfold firstIndex,origin in Xa;unfold j,firstIndex,origin in Ii;unfold t,d;lia|
   split;[exact A4|split;[exact Xa|exact N]]]]].
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v in * by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK,t in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka ltac:(lia) i (t+1) ltac:(lia)
     ltac:(unfold lin3e134_tok.expZ,expOK,t in *;lia))).
   replace (t+1) with (2+d) by (unfold t;lia). lia. }
 destruct Lh as (Ns & Tg).
 destruct (firstTag ka (tailOffset m) (tailSeed m) v) as [p|] eqn:Tp;[|exfalso;exact (Tg eq_refl)].
 assert (Rm:firstRoom ka (tailOffset m) (tailSeed m) v t \/ lin3v09_head.exactRoom ka i t g).
 { destruct Guard as [G1|G1];[left;exact G1|right].
   exact (lin3v09_site.room_more ka i t _ g Pay G1). }
 unfold leanGap.
 exact (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tp Rm H Exp Pay C).
Qed.
Lemma end_obj (gl:N) z : lin3e51_sweepv.objsV [lin3e51_sweepv.OA [] gl] z=Dd *> [S0]^^(N.to_nat gl) *> z.
Proof. reflexivity. Qed.
Theorem three_pinch_lean n q Fb g cr R Rr src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=leanGap k (i0K k+(a-2)) t g in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 lin3v09_site.roomGuard n q lin3e787_stop.CrossThree -> leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (fun e=>lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (sweep_size m+3*PK k+9+u*(PK k+3)+t)
     (lin3e105_skel.rN (cr-bneed p)) e) (den Rr) dst.
Proof.
 intros m k t h a u p gl Ev Two Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc (Clo & Chi) HR Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 destruct (three_series_lean n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N).
 fold m k t h a u in Ser,T14,Sm,U1,A4,Xa,N. fold gl in Ser.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;lia).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by lia.
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(lia) ltac:(lia) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(lia) ltac:(lia) F1) as (d2 & V2 & F2).
 destruct (series_walkT 8 k _ t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(lia) ltac:(lia) F2)
   as (d3 & w1 & obj & len & Step & Ph & I & Eq).
 set (b:=lastSide true u) in *.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z) by lia.
   unfold gl,leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   split;[lia|]. rewrite gap_res by lia. exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Lim:w1+p+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. nia. }
 assert (Qc2:w1+p+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. nia. }
 assert (Bq:forall x,x<=w1+p+6 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z).
 { intros x Hx. exact (small_cost (P0K k) x ltac:(lia) ltac:(lia)). }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;lia)) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;lia)) as Cu.
 pose proof (Bq w1 ltac:(lia)) as Va. pose proof (Bq (2+w1) ltac:(lia)) as Vb. pose proof (Bq (3+w1) ltac:(lia)) as Vc.
 pose proof (Bq (2+w1+p) ltac:(lia)) as Vd. pose proof (Bq (3+w1+p) ltac:(lia)) as Ve.
 pose proof (Bq (2+w1+p+1) ltac:(lia)) as Vf. pose proof (Bq (3+w1+p+1) ltac:(lia)) as Vg.
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Fin:exists d4 e,vend d3 true gl=Some d4 /\ vitemV d4 (Bword (PK k) cr)=Some e /\
   lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (w1+p+5) (lin3e105_skel.rN (cr-bneed p)) e).
 { destruct b;cbn [phase_r] in Ph.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:(lia) X0 ltac:(lia)
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;lia)) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) KE 1 w1 d3 gl KV 1 (3+w1) ltac:(unfold lin3f10_guard.rOK;lia)
       ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false (3+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;lia)
       ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (3+w1+p+2) by lia. exact Mf.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:(lia) X0 ltac:(lia)
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;lia)) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) K1 0 w1 d3 gl KE 1 (2+w1) ltac:(unfold lin3f10_guard.rOK;lia)
       ltac:(lia) ltac:(lia) ltac:(discriminate) P9 ltac:(lia) ltac:(lia) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) true (2+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) ltac:(fold p;lia) ltac:(lia) ltac:(fold p;lia)
       ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(fold p;lia) ltac:(fold p;lia) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (2+w1+p+3) by lia. exact Mf. }
 destruct Fin as (d4 & e & E4 & E & Mf).
 assert (E4':vobj d3 (lin3e51_sweepv.OA [] gl)=Some d4) by exact E4.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E4') (vitemVM_ok _ _ _ E))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite end_obj,<-HR in X.
 rewrite <-!markers,<-(Eq R) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 exists e,W',G',t'. split;[|split;[exact Rp'|split;[reflexivity|]]].
 - replace (q0+3*PK k+9+u*(PK k+3)+t) with (w1+p+5) by (unfold p;lia). exact Mf.
 - refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
   unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. lia.
Qed.
