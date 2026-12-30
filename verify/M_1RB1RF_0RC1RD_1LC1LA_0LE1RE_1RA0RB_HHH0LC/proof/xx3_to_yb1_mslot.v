(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_e24_law_p1 e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e122_to_i44_rear e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e33_to_e108_tow
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e9_to_e16_pi exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep h95_to_xx3_read xe2_to_xy4_adic xy4_to_xz6_num.
From L3 Require lin3e15_ucls.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3xx3_deep.
(* Above every strip the whole train falls after P - f drops. *)
Import List lin3e17_law lin3e772_index lin3e775_seed lin3xu2_core lin3r_rules lin3b1_jump lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue
 lin3e774_land lin3xu2_seed lin3xu9_cast lin3xu9_mark.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Definition fallBounds P f x :=
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1)%nat x in
 length (sixLabel P::ws)=(P-f)%nat /\ (f+1<=n<=P)%nat /\ (q+n=P+f)%nat /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2.
Lemma all_fell P f x : fallBounds P f x ->
 let '(_,(q,_,T,_)):=cascadeH P (P-f-1)%nat x in fellAll q T.
Proof.
 unfold fallBounds. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]].
 intros (_ & _ & _ & _ & A & _). unfold fellAll. pose proof (scale_pos f). lia.
Qed.
(* The marker bounds, residue and amount left for the train are
   consequences of the same cascade. The price exclusion rules
   out a remainder smaller than the floor. *)
Theorem deep_numbers P f h x : lin3xz3_num.adicAt P f x -> RegSz P ->
 windowed P h x -> (h<f)%nat -> (exists a b G,highSlot P x a b G) ->
 512*scale P<15*chargeAt P x -> x<=9*scale P -> fallBounds P f x.
Proof.
 intros Ad R Win Hf0 (a & b & G & Sl) Hi X9.
 pose proof (proj1 (lin3xw4_res.window_width P h x Win)) as H2.
 pose proof (lin3xu9_cast.fam_windowed P h x Win) as W.
 pose proof (proj1 R) as P0. pose proof (proj1 Ad) as (_ & Fl1 & Fl2 & _).
 assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (X0:0<=x) by (unfold chargeAt in Hi;lia).
 pose proof (beyond_strip P (S (P-f-1)) x ltac:(lia) Hi) as Top.
 pose proof (visitHG P h x a b G (P-f-1) H2 ltac:(lia) W Sl Top) as V.
 unfold fallBounds. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]].
 destruct V as [(F & St & (Ed & T4) & _) Read].
 destruct (label_bounds P (S (P-f-1)) x f (64*(scale P*scale P)) ws v R ltac:(lia)
   Top X9 ltac:(lia) Read) as (_ & _ & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by (clear - Fl3 P0;lia). assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq.
 assert (Deep:scale f<= -T-8*Z.of_N (LpN q)-6).
 { apply Z.nlt_ge. intro Not.
   apply (lin3xz3_num.above_empty P f x Ad (P-n)%nat ltac:(lia) ltac:(change (4^Z.of_nat P) with (scale P);lia)).
   change (4^Z.of_nat P) with (scale P).
   destruct St as (_ & (_ & _ & E) & Ng & _). pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A.
   replace (P-(P-n))%nat with n by lia.
   replace (f+(P-n))%nat with q by lia.
   replace (S P-(P-f))%nat with (S f) in A by lia. rewrite !scaleS in A.
   (* The raised price and the length of the train have the same
      term 160·4^q. It cancels from the upper bound. *)
   assert (Eq:15*T-8*scale n= -(scale (P-n)*(15*chargeAt P x-512*scale P))-160*scale q).
   { rewrite E. unfold lowStart.
     replace (15*(24*scale P-chargeAt P x+raise P (P-f)%nat)-8*scale P)
       with (512*scale P-15*chargeAt P x-160*scale f) by lia.
     replace q with (P-n+f)%nat by lia. rewrite scale_add. ring. }
   unfold marginSize in Ng. clear - Eq Lq Ng Not. lia. }
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[(clear - N Nl;lia)|]. split;[exact Qe|]. split;[exact All|]. split;[split;[exact Deep|]|].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & _ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by (clear - Nl;lia). change (scale 0) with 1 in Tr. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(clear - N;lia)). lia.
 - clear - T4. lia.
Qed.
End lin3xx3_deep.

Module lin3xx3_fall.
(* The tape after P - f drops, from its numbers: P - f + 2 markers that end on residue 2, a train, a payment of residue 2, a second train. *)
Import lin3r_rules lin3e20_zone lin3e35_kap lin3e525_tick lin3b1_jump lin3e227_upper lin3e774_residue lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3e93_sweep.p4 tollL LpN.
Lemma mod4_two z : (0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2.
Proof. intros Z0 M. unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact M. Qed.
Lemma fall_shape P f z : lin3xx3_fit.floorOK P f -> 976<=P -> lin3xx3_deep.fallBounds P f z ->
 exists g0 gs J n r0,Forall (fitF P f) (g0::gs) /\ (forall c,endRes c (g0::gs)=2) /\ 1<=J<=2*P /\ f+1<=n<=P /\ length (g0::gs)+J+n=2*P+2 /\ (fitF P f r0 /\ rN r0=2) /\
  forall g X,leanBack P (P-f-1) z g X=trailRuns (g0::gs) (runsA J (Some r0) (runsA n (Some g) X)).
Proof.
 intros Fo Big Nm. unfold lin3xx3_deep.fallBounds in Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia).
 destruct (cascadeH P (P-f-1) z) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - X1; nia)).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hf. pose proof (scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (fitF P f) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. (clear - Big Fl3 H1 Hf Hs LP Pn Sq X1; lia).
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xx3_fit.fitF. (clear - Big Fl3 H1 Hm Hs Pn Sq X1; lia).
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3;lia)). exact (lin3xx3_read.six_fit P f q Fo ltac:(clear - Big Fl3 N Q;lia) ltac:(clear - Big Fl3 N Q;lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (sixGap q) by (rewrite <-lin3xe3_bottom.six_as;(clear - Big Fl3;lia)). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P-f+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;(clear - Big Fl3 Len;lia)).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;(clear - Big Fl3 Ln;lia)|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:fitF P f r0).
 { unfold lin3xx3_fit.fitF,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 exists g0,gs,q,n,r0. split;[exact Ld|]. split;[exact Le|]. split;[(clear - Big Fl1 Fl3 N Q;lia)|]. split;[exact N|]. split;[(clear - Big Fl3 Ln Q;lia)|]. split;[exact (conj Rf (mod4_two _ Rz Rm))|].
 intros g X. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
Local Notation tailF := lin3xv4_read.frontL.
Definition tailG x P (b:option N) : nat := match b with None => 2*P+7 | Some _ => 4*P+(10+x) end.
Definition tailGain (side:bool) x P b :=
 if side then tailG x P b+(1-x) else tailG x P b.
Section Trains.
Variables (x P f:nat) (mg:Z) (g:N) (b:option N).
Hypothesis X01 : x<=1.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis R0 : lin3f10_guard.rOK mg.
Hypothesis R1 : lin3f10_guard.rOK (mg+1).
Hypothesis Fe : fitF P f g.
Hypothesis W : lin3xt2_read.wordAt P (rN g) b.
(* two trains, then the slot *)
Theorem tape_read J n g0 gs r0 : Forall (fitF P f) (g0::gs) -> (forall c,endRes c (g0::gs)=2) -> 1<=J<=2*P -> f+1<=n<=P -> length (g0::gs)+J+n=2*P+2 -> fitF P f r0 /\ rN r0=2 ->
 forall side,lin3xv7_root.readAt side x mg P
   (fun X=>trailRuns (g0::gs) (runsA J (Some r0) (runsA n (Some g) (runsB P b X))))
   (tailF b) (tailGain side x P b).
Proof.
 intros Fit Last Kb Nb Sum (Rf & Rr) side y s Y Lim Fr. pose proof (proj1 Rg) as Big.
 destruct (lin3xx3_read.two_trains side x P f J n g0 gs r0 g mg y s X01 Fo
   Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 set (a:=if side then 1-x else 0) in *. assert (A:a<=1) by (unfold a;destruct side;lia).
 destruct (lin3ya4_miss1.word_after lin3f27_link.FV x (mg+1) P b (rN g) (y+2*P+7+a) e X01 ltac:(lia) R1 W
   ltac:(lia) ltac:(lia) Mg) as (o2 & l2 & fe & S2 & M2 & D2).
 do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run S2)|].
 split;[|intro T;rewrite D,D2;reflexivity].
 replace (y+tailGain side x P b) with
   (y+2*P+7+a+match b with None=>0 | Some _=>2*P+(3+x) end)
   by (unfold a,tailGain,tailG;destruct side,b;lia).
 exact M2.
Qed.
(* the tape after P - f drops, from its numbers *)
Theorem fall_read z : lin3xx3_deep.fallBounds P f z ->
 forall side,lin3xv7_root.readAt side x mg P (fun X=>leanBack P (P-f-1) z g (runsB P b X)) (tailF b) (tailGain side x P b).
Proof.
 intros Nm side y s Y Lim Fr. destruct (fall_shape P f z Fo ltac:(pose proof (proj1 Rg);lia) Nm) as (g0 & gs & J & n & r0 & Fit & Le & Jb & Nb & Sum & Rf & Sh).
 destruct (tape_read J n g0 gs r0 Fit Le Jb Nb Sum Rf side y s Y Lim Fr) as (o & l & e & Run & Mg & D). exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite Sh. exact (D X).
Qed.
End Trains.
Lemma end_floor P f g b {u v} : lin3xx3_fit.floorOK P f -> lin3e38_sz.RegSz P -> lin3xv7_root.slotPrice P u v g b -> fitF P f g /\ lin3xt2_read.wordAt P (rN g) b.
Proof. intros Fo Rg E. destruct (lin3xv7_root.end_fit P g b Rg E) as ((A & B) & Se). split;[|exact Se]. pose proof (lin3xx3_fit.floor_le P f Fo). unfold lin3xx3_fit.fitF. lia. Qed.
End lin3xx3_fall.

Module lin3xx4_read.
(* A leaned visit leaves a leading train of size K. The price
   gap D is at least 8 L(f) and the landing ensures K > f.
   Thus every marker can use the same floor as the rest. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e714_reserve lin3e714_step
 lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3i03_meter lin3xv4_read lin3xu3_core lin3b1_jump.
Local Opaque p4 BQ tollL LpN.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
(* On the second entrance a single train ends at KE. The first
   entrance reaches KV. Two trains always finish at KV. *)
Definition wordGain (side:bool) h P (b:option N) :=
 match b with None => 0 | Some _ => 2*P+((if side then 5 else 3)+h) end.
Definition gain (side:bool) h P (a b:option N) :=
 match a with
 | Some _ => lin3xx3_fall.tailGain side h P b
 | None => P+5-lin3exi_bottom.offset side h+wordGain side h P b
 end.
Definition exitFront (side:bool) a b := if side then front1 a b else frontL b.
Lemma gain_bounds side h P a b : h<=1 -> P+3<=gain side h P a b<=4*P+13.
Proof.
 intro H. destruct side,a,b;cbn [gain wordGain lin3exi_bottom.offset lin3xx3_fall.tailGain lin3xx3_fall.tailG];lia.
Qed.
Section Lean.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Lo : (AP P<x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation gs := (lin3xt2_read.tailGs P K x).
Lemma lead_fit : Forall (fitF P f) (sixGap P::gs).
Proof.
 pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf.
 assert (Kh:f<K).
 { destruct (le_lt_dec K f) as [H|H];[exfalso|exact H].
   assert (U:lin3e108_end.UKg P=tollL P) by exact (lin3e108_end.UKg_C P).
   rewrite U,(lin3e108_end.UKg_gen K ltac:(lia)) in Dk.
   pose proof (lin3e17_law.LpN_Z K) as Lk. fold (scale (S K)) in Lk.
   pose proof (lin3xu9_mark.scale_mono (S K) (S f) ltac:(lia)). lia. }
 assert (Mid:(p4 f<=3*D+12<=64*p4 (Pnx P))%Z).
 { pose proof (lin3h78_wide.toll_form P Rg). pose proof (lin3h78_wide.ap_form P Rg).
   pose proof (lin3x11_debris.p4_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Pu.
   rewrite lin3e774_residue.scaleS in Lf. change (4^Z.of_nat P)%Z with (scale P) in *.
   rewrite !lin3xv7_root.p4_scale in Pu|-*. pose proof (lin3e774_residue.scale_pos P). lia. }
 constructor;[exact (lin3xx3_read.six_fit P f P Fo ltac:(lia) (le_n _))|].
 unfold lin3xt2_read.tailGs,lin3e108_l1.leanGs. apply Forall_app. split.
 - rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I.
   replace (N.of_nat (6*lin3k_phi.Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;lia).
   exact (lin3xx3_read.six_fit P f (K+i) Fo ltac:(lia) ltac:(lia)).
 - constructor;[unfold lin3xx3_fit.fitF;pose proof (p4_nonneg f);lia|].
   constructor;[|constructor]. rewrite lin3xe3_bottom.six_as.
   exact (lin3xx3_read.six_fit P f K Fo ltac:(lia) ltac:(lia)).
Qed.
Variable G:N.
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Rest : (p4 f<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Theorem read_slot a b : slotRead P G a b ->
 forall h mg,h<=1 -> rOK mg -> rOK (mg+1) -> forall side,
 lin3xv7_root.readAt side h mg P
   (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T))
   (exitFront side a b) (gain side h P a b).
Proof.
 intros W h mg H R0 R1 side. pose proof (proj1 Rg) as Big.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Fl.
 pose proof (p4_nonneg f) as Pos.
 assert (Fit:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite Z2N.id;lia).
 pose proof (rest_res P x G (p4 f) Pos (proj1 Rest)) as Res.
 destruct (lin3xt2_read.tail_shape P K x KP) as (Len & Lr).
 assert (Last:forall c,endRes c (sixGap P::gs)=2) by (intro c;apply Lr).
 destruct a as [y|];cbn [slotRead] in W.
 - destruct W as (R & A & B).
   assert (Nb:f+1<=P<=P) by
     (destruct Fo as (_ & _ & F & _);pose proof (Nat.div_mod_eq P 2);lia).
   replace (exitFront side (Some y) b) with (frontL b) by (destruct side,b;reflexivity).
   exact (lin3xx3_fall.tape_read h P f mg y b H Rg Fo R0 R1
     ltac:(unfold lin3xx3_fit.fitF;lia) B K P (sixGap P) gs g lead_fit Last ltac:(lia)
     Nb ltac:(cbn [length];lia) (conj Fit (eq_trans Res R)) side).
 - intros q s Q Lim Fr.
   destruct (lin3exi_bottom.lead_read side h mg P (p4 f) (sixGap P) gs K g q s
     H R0 ltac:(lia) Fl (fun z=>lin3xx3_fit.cost_f P f z Fo) lead_fit Last
     ltac:(lia) Fit Q ltac:(cbn [length];lia) Fr) as (e & V & M).
   cbn [length] in M. rewrite Len,Res in M.
   replace (S (P-K+1)+K+3) with (P+5) in M by lia.
   assert (Off:lin3exi_bottom.offset side h<=1) by (destruct side;cbn [lin3exi_bottom.offset];lia).
   destruct (lin3ya4_miss1.word_after (if side then lin3f27_link.FE else lin3f27_link.FV) h (mg+1) P b (rN G) (q+(P+5-lin3exi_bottom.offset side h)) e H ltac:(lia) R1 W
     ltac:(lia) ltac:(lia) ltac:(destruct side;exact M)) as (o & l & e1 & Run & A & Dn).
   do 2 eexists. exists e1.
   split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V) Run)|]. split.
   + cbn [gain]. rewrite Nat.add_assoc.
     replace (exitFront side None b) with (lin3ya4_miss1.wordFront (if side then lin3f27_link.FE else lin3f27_link.FV) b) by (destruct side,b;reflexivity).
     replace (wordGain side h P b) with (lin3ya4_miss1.wordStep (if side then lin3f27_link.FE else lin3f27_link.FV) h P b)
       by (destruct side,b;cbn [wordGain lin3ya4_miss1.wordStep];lia). exact A.
   + intro T. change (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K None b T))
       with (trailRuns (sixGap P::gs) (runsA K (Some g) (runsB P b T))).
     rewrite (view_unit _ K _ _ ltac:(lia)),Dn. reflexivity.
Qed.
End Lean.
(* The row and root slots are shifted by one date. Their fields
   still have the same four shapes. The bare gap is already
   tagged at the next size. With a saved word alone we need the
   middle payment. A separate fee leaves the six-gap marker. *)
Local Notation KR := lin3e9_unit.KR.
Definition gapBound P y (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => True
 | None,Some _ => (KR P+tollL P<=Z.of_N G)%Z
 | Some _,_ => (867*scale P<=100*y)%Z
 end.
Theorem gap_fits P f y v : lin3e38_sz.RegSz P -> lin3xx3_fit.floorOK P f ->
 (AP P<y<tollL P)%Z -> lin3i42_link.botOKG P (lin3f27_link.FE,3) v ->
 snd (lin3i42_link.botG (lin3f27_link.FE,3) v)=3 -> gapBound P y v ->
 let '(_,G,a,b):=v in
 (p4 f<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ slotRead P G a b.
Proof.
 intros Rg Fo Price Ok Tag Fund.
 pose proof (lin3h78_wide.toll_form P Rg). pose proof (lin3h78_wide.ap_form P Rg).
 pose proof (lin3e38_sz.KR_R P Rg). pose proof (lin3e38_sz.L_A P Rg).
 pose proof (lin3xe3_bottom.six_val P). pose proof (lin3w11_rows.size_pow P (proj1 Rg)).
 pose proof (lin3xx3_fit.floor_size P f Fo).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;unfold Pnx;lia. }
 destruct v as [[[j G] a] b]. unfold gapBound,scale in Fund. rewrite <-(p4_eq P) in *.
 destruct a as [g|],b as [sv|];cbn [lin3i42_link.botOKG lin3i42_link.botG snd fst] in Ok,Tag,Fund.
 - destruct Ok as (_ & -> & ((L & U) & Rn) & Word).
   split;[lia|]. split;[apply lin3e111_int.six_res|]. split;[lia|exact (conj Rn Word)].
 - destruct Ok as (_ & _ & -> & Fee).
   split;[lia|]. split;[apply lin3e111_int.six_res|exact (conj Fee Tag)].
 - destruct Ok as (_ & _ & ((L & U) & Rn) & Word).
   split;[lia|exact (conj Rn Word)].
 - destruct Ok as (((L & U) & Rn) & _).
   split;[lia|exact Rn].
Qed.
(* The amount that remains after a descent pays for reading.
   The same bound includes enough room to make the descent. *)
Import lin3e41_tow lin3e573_order.
Theorem lean_visit d r t m f G a b :
 let P:=dP d in let y:=valueAt d r t m in
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> m<=t ->
 (forall i,i<m -> (dlo d<=valueAt d r t i<=AP P)%Z ->
    lin3e15_ucls.LandG (dcl d) P (Z.to_N (valueAt d r t i))) ->
 lin3e695_drop.linedUp d -> (y mod lin3e9_inv.mZ (dh d)=dc d)%Z ->
 (AP P<y<tollL P)%Z -> lin3xz3_num.adicAt P f y ->
 (p4 f<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z -> slotRead P G a b ->
 exists B,(lin3e664_solid.intact d r t m -> forall T,lin3e716_turn.slotWalk d r t m G a b T (B T)) /\
   forall h mg,h<=1 -> rOK mg -> rOK (mg+1) -> forall side,
   exists n,P+3<=n<=4*P+13 /\ lin3xv7_root.readAt side h mg P B (exitFront side a b) n.
Proof.
 intros P y (V & _) Rp M Land Li Mk Price Ad Rest W.
 pose proof (proj1 Ad) as Fo. pose proof (proj1 (proj2 V)) as Rg.
 pose proof (proj2 (lin3e695_drop.aligned_drop d y Li Mk Price)) as Drop.
 assert (Room:lin3xt2_walk.lean_room P y G).
 { pose proof (lin3xx3_fit.floor_size P f Fo). split;lia. }
 exists (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P y G (lin3e716_rear.fall d y) a b T)).
 split;[intros Old T;exact (lin3xv4_visit.lean_turn d r t m G a b T V Rp M Land Drop Old Room Price)|].
 intros h mg H R0 R1 side. exists (gain side h P a b). split;[apply gain_bounds;exact H|].
 destruct Drop as (KP & Dk & _).
 pose proof (lin3xz3_num.toll_gap P f y Ad _ (lin3h78_wide.toll_form P Rg) (proj2 Price)) as Hi.
 exact (read_slot P f _ y Fo Rg (proj1 Price) Hi KP Dk G Rest a b W h mg H R0 R1 side).
Qed.
End lin3xx4_read.
