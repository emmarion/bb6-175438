(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_e24_law_p1 e108_to_xv8_fall e111_conv_to_int e122_to_i44_rear e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e33_to_e108_tow
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e478_to_e478_gen e494_to_h10_route
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e702_to_xd9_head e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e9_to_e16_pi exi_to_xt2_walk exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep h95_to_xx3_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation endRes := lin3exi_bottom.endRes.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3xx3_deep.
(* The fall of lin3xv9_deep after P - f drops, for any floor f. Register only. *)
Import List lin3e17_law lin3e772_index lin3e775_seed lin3xu2_core lin3r_rules lin3b1_jump lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue
 lin3e774_land lin3xu2_seed lin3xu9_cast lin3xu9_mark.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Notation deep_marks := lin3xv9_deep.deep_marks.
Definition deepFall P f x : Prop := let '(_,(q,_,T,_)):=cascadeH P (P-f-1)%nat x in T+8*Z.of_N (LpN q)+6+scale f<=0.
Theorem deep_numbers P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> deepFall P f x ->
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1)%nat x in
 length (sixLabel P::ws)=(P-f)%nat /\ (f+1<=n<=P)%nat /\ (q+n=P+f)%nat /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2 /\ fellAll q T.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Deep.
 pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 4 ltac:(clear;lia)) as D4.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(clear - D4 Fl3 J M4 P0;lia) W Sl Hi ltac:(replace (P-S (P-f-1)%nat)%nat with f by (clear - D4 Fl1 Fl3 M4 P0;lia);(clear - D4 Fl3 H0 Lh M4 P0;lia)) ltac:(clear - Bg D4 Fl1 Fl3 H2 Hf J KE LA Lh M4 NA X0 XX;lia) ltac:(clear - Bg LA XX;lia)) as V.
 unfold deepFall in Deep. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & (Ed & T4) & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by (clear - D4 Fl3 M4 P0;lia). assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq.
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[(clear - N Nl;lia)|]. split;[exact Qe|]. split;[exact All|]. split;[split;[lia|]|split].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by (clear - Nl;lia). change (scale 0) with 1 in Tr. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(clear - N;lia)). lia.
 - assert (Z4:exists c,T=4*c) by (exists (T/4);pose proof (Z.div_mod T 4 ltac:(clear;lia));(clear - Nl Q Qe T4;lia)). destruct Z4 as (c & ->).
   replace (-(4*c)-8*Z.of_N (LpN q)-6) with (2+(-c-2*Z.of_N (LpN q)-2)*4) by ring. rewrite Z.mod_add by (clear;lia). reflexivity.
 - unfold fellAll. lia.
Qed.
(* where it fails *)
Theorem deep_window P f h x a b G : lin3xx3_fit.floorOK P f -> RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+(P-f)%nat<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> ~deepFall P f x ->
 exists t,(t<P)%nat /\ 8*scale (P-t)-160*scale (f+t)<scale t*(15*chargeAt P x-512*scale P)<8*scale (P-t)+15*scale f+50.
Proof.
 intros Fo R M4 H2 J W Sl Hi X0 Not.
 pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). clear Fl2. change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 2 ltac:(lia)) as D2.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (scale_mono f (P-S (P-f-1)%nat) ltac:(lia)) as Hm. pose proof (LpN_Z (P-S (P-f-1)%nat)) as Lm. fold (scale (S (P-S (P-f-1)%nat))) in Lm. rewrite scaleS in Lm.
 pose proof (deep_marks P h x a b G (P-f-1)%nat (scale f+2) (64*(scale P*scale P)) H2 ltac:(clear - Fl3 J P0;lia) W Sl Hi ltac:(clear - Fl3 Hm Lh Lm P0;lia) ltac:(clear - Bg D2 Fl3 Hf KE LA Lh NA P0 X0 XX;lia) ltac:(clear - Bg LA XX;lia)) as V.
 unfold deepFall in Not. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]]. destruct V as (F & St & _).
 destruct F as (_ & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by lia. exists (P-n)%nat. split;[lia|].
 destruct St as (_ & (_ & E) & Ng & _). pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A.
 replace (P-(P-n))%nat with n by (clear - D2 Fl1 Fl3 N P0 Q;lia). replace (f+(P-n))%nat with (P-n+f)%nat by lia.
 assert (S1:scale (S P-(P-f)%nat)=4*scale f).
 { rewrite <-scaleS. f_equal. clear - Fl1 Fl3 P0;lia. }
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. assert (Up:scale (P-n)*scale (S P-(P-f)%nat)=scale (S q)) by (rewrite <-scale_add;f_equal;(clear - D2 Fl1 Fl3 N P0 Q;lia)).
 rewrite scale_add. unfold marginSize in Ng.
 set (y:=scale (P-n)) in *. set (Rr:=raise P (P-f)%nat) in *. set (u:=scale (S P-(P-f)%nat)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (hh:=scale f) in *.
 rewrite scaleS in A. fold X in A. unfold lowStart in E. fold X c in E.
 assert (F1:15*T-8*scale n=y*(512*X-15*c)-40*(y*u)).
 { rewrite E. replace (15*(24*X-c+Rr)-8*X) with (512*X-15*c-40*u) by lia. ring. }
 assert (G0:y*u=4*(y*hh)) by (rewrite S1;ring). rewrite Up in F1,G0.
 replace (y*(512*X-15*c)) with (-(y*(15*c-512*X))) in F1 by ring. clear - D2 E F1 Fl1 Fl3 G0 Lq Ng Not P0 Rr S1 Up X c hh u y;lia.
Qed.
End lin3xx3_deep.

Module lin3xz3_train.
(* Two trains read at either head digit x, with the floor 4^f in place of 4^(P/2),
   f any index with lin3xx3_fit.floorOK.  f = P/2 is one (lin3xx3_fit.half_floor). *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_step lin3e714_train
 lin3e718_object lin3e93_sweep lin3f10_guard lin3f27_link lin3i03_meter.
Local Notation frontX := lin3xu3_core.frontX.
Local Opaque p4 BQ.
Section Read.
Variables (x P f:nat).
Hypothesis X01 : x<=1.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Theorem first_train K (g0:N) gs (r0:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> length (g0::gs)+K<=4*P -> fitF P f r0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+(length (g0::gs)+K+3)) (rN r0) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) T)) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & _). intros Fit Last Kb Sum Rf O0 O1 Q Lim H.
 destruct (lin3exi_bottom.lead_read x mg P (p4 f) g0 gs K r0 q s O0 O1 ltac:(lia) (lin3xx3_fit.floor_le P f Fo) (fun y=>lin3xx3_fit.cost_f P f y Fo) Fit Last ltac:(lia) Rf Q ltac:(lia) H) as (e & E & M).
 do 2 eexists. exists e. split;[exact (fullM_motion _ _ _ _ E)|]. split;[exact M|]. intro T. rewrite (view_unit (g0::gs) K r0 _ (proj1 Kb)). reflexivity.
Qed.
Theorem next_train n (fee:N) mg q s : f+1<=n<=P -> fitF P f fee -> rOK mg -> 64<=q -> q+(2*P+12)<=limit P -> margin mg (p4 (Pnx P)) KV x q 2 s ->
 exists o l e,StepM s o l e /\ margin mg (p4 (Pnx P)) KV x (q+n+2) (rN fee) e /\ forall T,den (runsA n (Some fee) T) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). clear Fl2.
 intros Nb Fe O1 Q Lim H3. set (C:=Pnx P) in *. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. set (w:=p4 f) in *.
 assert (Cost:forall j,j<=2*P+12 -> (BQ (q+j)<=w)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. unfold lin3xx3_fit.fitF in Fe. fold C w in Fe.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
 pose proof (lin3xx3_read.six_fit P f (n-1) Fo ltac:(clear - Fl1 Nb;lia) ltac:(clear - Big Nb;lia)) as S1. unfold lin3xx3_fit.fitF in S1. fold C w in S1.
 destruct (lin3e714_step.rejoin_two mg (p4 C) x q s (sixGap (n-1)) R ltac:(lia) ltac:(lia) ltac:(lia) H3 ltac:(lia) ltac:(lia)) as (s4 & E4 & H4).
 unfold sixGap in H4. rewrite lin3e111_int.six_res in H4.
 destruct (scale_six mg C KE x (n-1) R ltac:(unfold C,Pnx;(clear - Big;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big Nb;lia)) q s4 ltac:(clear - Q;lia) ltac:(clear - Big C LC Lim Nb;lia) H4) as (s5 & E5 & H5).
 pose proof (Cost (n-1) ltac:(lia)) as C5.
 destruct (bank_end mg (p4 C) KE x (q+(n-1)) s5 fee KV x (3+(q+(n-1))) R ltac:(clear - C C5 Hf Mono w;lia) ltac:(clear - C X1;lia) ltac:(clear - Fl1 Nb Q;lia) ltac:(discriminate) H5 ltac:(clear - C C5 Fe w;lia) ltac:(clear - C Fe w;lia) eq_refl) as (s6 & E6 & H6).
 replace (3+(q+(n-1))) with (q+n+2) in H6 by lia.
 assert (Y2:vobj s (OA ([]++dtsN n) fee)=Some s6).
 { replace n with (S (n-1)) at 1 by lia. cbn [vobj app dtsN vtrain]. unfold sixGap in E4. rewrite E4,E5. exact E6. }
 do 2 eexists. exists s6. split;[exact (fullM_motion _ _ _ _ Y2)|]. split;[exact H6|].
 intro T. change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
Theorem two_trains K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+2*P+7) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). clear Fl2.
 intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H.
 destruct (first_train K g0 gs r0 mg q s Fit Last Kb ltac:(lia) Rf O0 O1 Q Lim H) as (o1 & l1 & s1 & S1 & M1 & D1). rewrite Rr in M1.
 destruct (next_train n fee (mg+1) (q+(length (g0::gs)+K+3)) s1 Nb Fe O1 ltac:(unfold Pnx in Q;lia) ltac:(lia) M1) as (o2 & l2 & s2 & S2 & M2 & D2).
 do 2 eexists. exists s2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 S2)|].
 split;[replace (q+2*P+7) with (q+(length (g0::gs)+K+3)+n+2) by (clear - Sum;lia);exact M2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
End Read.
End lin3xz3_train.

Module lin3xx3_fall.
(* An odd root above the ladder, for any floor f (lin3xx3_fit.floorOK): the reading after P - f drops (fall_read), and the lean one for toll - x >= 8 LpN f
   (lean_read), from the tape's numbers. *)
(* The tape after P - f drops, from its numbers: P - f + 2 markers that end on residue 2, a train, a payment of residue 2, a second train. *)
Import lin3r_rules lin3e20_zone lin3e35_kap lin3e525_tick lin3b1_jump lin3e227_upper lin3e774_residue lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3e93_sweep.p4 tollL LpN.
Lemma mod4_two z : (0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2.
Proof. intros Z0 M. unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact M. Qed.
Lemma fall_shape P f z : lin3xx3_fit.floorOK P f -> 976<=P -> (let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) z in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T) ->
 exists g0 gs J n r0,Forall (fitF P f) (g0::gs) /\ (forall c,endRes c (g0::gs)=2) /\ 1<=J<=2*P /\ f+1<=n<=P /\ length (g0::gs)+J+n=2*P+2 /\ (fitF P f r0 /\ rN r0=2) /\
  forall g X,leanBack P (P-f-1) z g X=trailRuns (g0::gs) (runsA J (Some r0) (runsA n (Some g) X)).
Proof.
 intros Fo Big Nm. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia).
 destruct (cascadeH P (P-f-1) z) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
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
Definition tailF (b:option N) : lin3f27_link.front := match b with None => lin3f27_link.FV | Some _ => lin3f27_link.F1 end.
Definition tailG x P (b:option N) : nat := match b with None => 2*P+7 | Some _ => 4*P+(10+x) end.
Section Trains.
Variables (x P f:nat) (mg:Z) (g:N) (b:option N).
Hypothesis X01 : x<=1.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Ch : lin3e39_sz.ChSz P.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis R0 : lin3f10_guard.rOK mg.
Hypothesis R1 : lin3f10_guard.rOK (mg+1).
Hypothesis Fe : fitF P f g.
Hypothesis Se : lin3xv7_root.slotEnd P g b.
(* two trains, then the slot *)
Theorem tape_read J n g0 gs r0 : Forall (fitF P f) (g0::gs) -> (forall c,endRes c (g0::gs)=2) -> 1<=J<=2*P -> f+1<=n<=P -> length (g0::gs)+J+n=2*P+2 -> fitF P f r0 /\ rN r0=2 ->
 lin3xv7_root.readP x mg P (fun X=>trailRuns (g0::gs) (runsA J (Some r0) (runsA n (Some g) (runsB P b X)))) (tailF b) (tailG x P b).
Proof.
 intros Fit Last Kb Nb Sum (Rf & Rr) y s Y Lim Fr. pose proof (proj1 Rg) as Big.
 destruct (lin3xz3_train.two_trains x P f X01 Fo J n g0 gs r0 g mg y s Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D). change (rN g) with (lin3e105_skel.rN g) in Mg.
 destruct b as [gf|];cbn [tailF tailG lin3xu3_core.digit lin3f27_link.fK lin3xv7_root.slotEnd] in *.
 - destruct Se as (Yr & Pb & Rb). rewrite Yr in Mg. pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word x P X01 gf (mg+1) (y+2*P+7) e Ch Pb Rb R1 ltac:(lia) WE Mg) as (o2 & l2 & fe & S2 & M2 & D2).
   do 2 eexists. exists fe. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run S2)|]. split;[replace (y+(4*P+(10+x))) with (y+2*P+7+(2*P+3+x)) by lia;exact M2|]. intro X. rewrite D,D2. reflexivity.
 - rewrite Se in Mg. exists o,l,e. split;[exact Run|]. split;[replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
Qed.
(* the tape after P - f drops, from its numbers *)
Theorem fall_read z : (let '(ws,(q,n,T,v)):=cascadeH P (P-f-1) z in
 length (sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (LpN q)-6) mod 4=2)%Z /\ fellAll q T) ->
 lin3xv7_root.readP x mg P (fun X=>leanBack P (P-f-1) z g (runsB P b X)) (tailF b) (tailG x P b).
Proof.
 intros Nm y s Y Lim Fr. destruct (fall_shape P f z Fo ltac:(pose proof (proj1 Rg);lia) Nm) as (g0 & gs & J & n & r0 & Fit & Le & Jb & Nb & Sum & Rf & Sh).
 destruct (tape_read J n g0 gs r0 Fit Le Jb Nb Sum Rf y s Y Lim Fr) as (o & l & e & Run & Mg & D). exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite Sh. exact (D X).
Qed.
End Trains.
Lemma end_floor P f g b : lin3xx3_fit.floorOK P f -> lin3e38_sz.RegSz P -> lin3xv7_root.oddEnd P g b -> fitF P f g /\ lin3xv7_root.slotEnd P g b.
Proof. intros Fo Rg E. destruct (lin3xv7_root.end_fit P g b Rg E) as ((A & B) & Se). split;[|exact Se]. pose proof (lin3xx3_fit.floor_le P f Fo). unfold lin3xx3_fit.fitF. lia. Qed.
(* ---- 8.67 X <= x, toll - x >= 8 LpN f : no drop *)
Section Lead.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Lo : (867*scale P<=100*x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Lemma lead_nums : (scale f<=D /\ 1000*D<=1997*scale P /\ 1000*scale f<=scale P /\ 3*Z.of_N (LpN P)=4*scale P-1 /\ 1000000<=scale P)%Z /\ f<K.
Proof.
 pose proof Fo as (_ & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
 pose proof (lin3e17_law.LpN_Z f) as Lh. fold (scale (S f)) in Lh. rewrite scaleS in Lh.
 pose proof (lin3xu9_mark.scale_mono (f+5) P ltac:(lia)) as M. rewrite scale_add in M. change (scale 5) with 1024%Z in M.
 split;[lia|]. destruct (le_lt_dec K f) as [H|H];[exfalso|exact H].
 rewrite <-(lin3xe3_num.toll_U P),(lin3e108_end.UKg_gen K ltac:(lia)) in Dk.
 pose proof (lin3e17_law.LpN_Z K) as Lk. fold (scale (S K)) in Lk. pose proof (lin3xu9_mark.scale_mono (S K) (S f) ltac:(lia)) as M2. rewrite (scaleS f) in M2. lia.
Qed.
Lemma lead_fit : Forall (fitF P f) (lin3exi_bottom.leadU P K x) /\ length (lin3exi_bottom.leadU P K x)=P-K+2 /\ (forall b,endRes b (lin3exi_bottom.leadU P K x)=2).
Proof.
 destruct lead_nums as ((A & B & C & L & G) & Kh). pose proof Fo as (_ & Fl1 & Fl2 & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - B G Hi L;nia)).
 unfold lin3exi_bottom.leadU,lin3e108_l1.leanGs. split;[|split].
 - constructor;[exact (lin3xx3_read.six_fit P f P Fo ltac:(lia) (le_n _))|]. apply Forall_app. split.
   + rewrite Forall_map. apply Forall_rev. unfold lin3e24_law.frB. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     replace (N.of_nat (6*lin3k_phi.Lp (K+i)+2)-2)%N with (sixGap (K+i)) by (rewrite <-lin3xe3_bottom.six_as;(clear - I KP;lia)). exact (lin3xx3_read.six_fit P f (K+i) Fo ltac:(lia) ltac:(lia)).
   + constructor;[unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale f);lia|]. constructor;[|constructor]. rewrite lin3xe3_bottom.six_as. exact (lin3xx3_read.six_fit P f K Fo ltac:(clear - Kh;lia) ltac:(clear - KP;lia)).
 - cbn [length]. rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. cbn [lin3exi_bottom.endRes]. rewrite (app_assoc _ [_] [_]:_ ++ [(Z.to_N (3*D+14)-2)%N;N.of_nat (6*lin3k_phi.Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma lead_rest : fitF P f (Z.to_N (Z.of_N (sixGap P)-4*D-12)) /\ rN (Z.to_N (Z.of_N (sixGap P)-4*D-12))=2.
Proof.
 destruct lead_nums as ((A & B & C & L & G) & Kh).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - B G Hi L;nia)).
 pose proof (lin3xe3_num.six_val P) as S6. split.
 - unfold lin3xx3_fit.fitF. rewrite (lin3xv7_root.p4_scale f). lia.
 - unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   pose proof (lin3e111_int.six_res P) as R. unfold lin3e105_skel.rN in R. apply (f_equal Z.of_nat) in R.
   rewrite N_nat_Z,N2Z.inj_mod in R. change (Z.of_N 4) with 4%Z in R. fold (sixGap P) in R.
   replace (Z.of_N (sixGap P)-4*D-12)%Z with (Z.of_N (sixGap P)+(-D-3)*4)%Z by ring. rewrite Z_mod_plus_full. exact R.
Qed.
End Lead.
Theorem lean_read x P f mg g b j z : x<=1 -> lin3e38_sz.RegSz P -> lin3e39_sz.ChSz P -> lin3xx3_fit.floorOK P f -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> fitF P f g -> lin3xv7_root.slotEnd P g b ->
 (867*scale P<=100*z)%Z -> (z+8*Z.of_N (LpN f)<=tollL P)%Z -> 1<=j<P -> (0<=lin3e108_end.UKg j-(lin3e108_end.UKg P-z))%Z ->
 lin3xv7_root.readP x mg P (fun X=>trailRuns [sixGap P] (lin3exi_walk.leanRear P z j (Some g) b X)) (tailF b) (tailG x P b).
Proof.
 intros X01 Rg Ch Fo O0 O1 Fe Se Lo Hi Kb Dk. intros y s Y Lim Fr. destruct (lead_fit P f j z Fo Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lead_rest P f j z Fo Rg Lo Hi Kb Dk) as R0.
 assert (E:lin3exi_bottom.leadU P j z=sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-z)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-z)+14))) in *. set (r0:=Z.to_N (Z.of_N (sixGap P)-4*(tollL P-z)-12)) in *.
 assert (Hh:f+1<=P<=P) by (destruct Fo as (_ & ? & ? & _);pose proof (Nat.div_mod_eq P 2);lia).
 assert (Sum:length (sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (tape_read x P f mg g b X01 Rg Ch Fo O0 O1 Fe Se j P (sixGap P) gs r0 Fit Le Kc Hh Sum R0 y s Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X),(lin3exi_bottom.rear_shape P j z (Some g) b X),E. reflexivity.
Qed.
End lin3xx3_fall.

Module lin3xx4_read.
(* The missing root at an even date, lean rear: the reading with the floor f (lin3xx3_fit.floorOK), for contacts with 867 X <= 100 x and x + 8 LpN f <=
   toll. The markers come from lin3xx3_fall.lead_fit. *)
Import lin3b2_rle lin3e20_zone lin3e111_marg lin3e227_upper lin3e525_tick lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f27_link
 lin3i03_meter.
Local Opaque p4 BQ.
Section Read.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Lemma rest_low G : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z -> (p4 f<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Proof.
 pose proof Fo as (_ & _ & F2 & _). pose proof (Nat.Div0.mul_div_le P 2) as H2. assert (M:(p4 f<=p4 (P-10))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;(clear - Big F2 H2;lia)). lia.
Qed.
Section Floor.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Lemma floor_facts : (0<=p4 f<=p4 P)%Z /\ (forall y,y<=limit P -> (BQ y<=p4 f)%Z) /\ Forall (fun h=>(p4 f<=Z.of_N h<=64*p4 (Pnx P))%Z) (lin3exi_bottom.leadU P K x).
Proof.
 split;[exact (conj (p4_nonneg f) (lin3xx3_fit.floor_le P f Fo))|]. split;[intros y Y;exact (lin3xx3_fit.cost_f P f y Fo Y)|exact (proj1 (lin3xx3_fall.lead_fit P f K x Fo Rg0 Hi HiF KP Dk))].
Qed.
Theorem read_leanF h G : h<=1 -> (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z -> forall mg a b q s,
 rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+12<=limit P -> lin3xu3_core.frontX h mg P q s ->
 exists obj len e,lin3i03_meter.StepM s obj len e /\ margin (mg+1) (p4 (Pnx P)) (fK (lin3xv4_read.frontL b)) (lin3xu3_core.digit (lin3xv4_read.frontL b) h) (q+lin3xv4_read.growH h P a b) 3 e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros H1 Gg mg a b q s R0 R1 W Q Lim. destruct floor_facts as (F1 & F2 & F3). exact (lin3xv4_read.read_slot h P K x G _ H1 Big KP F1 F2 F3 (rest_low G Gg) mg a b q s R0 R1 W Q ltac:(destruct a;lia)).
Qed.
End Floor.
End Read.
End lin3xx4_read.

Module lin3yb1_mslot.
(* The slot of the line's root row at date 4m+12+t, t = 0..3, from the root limit up to 4m+11+t alone.
   oddSlot  : t = 1 a full fee and no word, t = 3 the train cost of two early prices and a saved word;
   evenSlot : t = 0 the refund gap and no word, t = 2 the middle fee and a saved word. Each comes with the facts that a contact above AP needs. *)
Import List lin3e512_turn lin3e35_kap lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast lin3h15_e505_step.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation P k := (upperP k).
Local Notation KR := lin3e9_unit.KR.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation p4 := lin3e93_sweep.p4.
Lemma rich_slot P G : lin3e42_fast.RegA P -> lin3e288_reserve.rich P G ->
 (4096<=G)%N /\ (lin3e9_unit.KR P+lin3e227_upper.tollL P+4<=Z.of_N G)%Z.
Proof.
 intros R H. pose proof (proj1 (proj1 R)) as P0.
 assert (P1:1<=P) by (clear - P0;lia).
 pose proof (lin3e38_sz.KR_R P (proj1 R)) as A. pose proof (lin3e108_end.KR_UKg P P1) as B.
 assert (U:lin3e108_end.UKg P=lin3e227_upper.tollL P) by exact (lin3e108_end.UKg_C P).
 pose proof (lin3e38_sz.L_A P (proj1 R)) as L. pose proof (lin3e38_sz.A_big P (proj1 R)) as Bg.
 unfold lin3e288_reserve.rich in H. rewrite lin3e93_sweep.p4_eq in H.
 revert A B U L Bg H. generalize (4^Z.of_nat P)%Z, (Z.of_N (lin3b1_jump.LpN P)), (lin3e9_unit.KR P), (lin3e108_end.UKg P), (lin3e227_upper.tollL P).
 intros a l k u t A B U L Bg H. assert (Z:(1000000*a<=a*a)%Z) by (clear - Bg;nia). split;lia.
Qed.
Definition oddSlot (p:nat) (a b:option N) : Prop :=
 (exists g,a=Some g /\ b=None /\ lin3xu3_back.fullFee p g /\ lin3e776_enough.enoughSlot p g) \/
 (exists v1 v2 gf,a=Some (lin3e271_full.train_cost p v1 v2) /\ b=Some gf /\ lin3e722_price.earlyPrice p v1 /\ lin3e722_price.earlyPrice p v2 /\ lin3h97_link.pairOK p (lin3e271_full.train_cost p v1 v2) gf /\
   lin3e776_enough.enoughSlot p (lin3e271_full.train_cost p v1 v2)).
Definition evenSlot (p:nat) (G:N) (b:option N) : Prop :=
 (4096<=G)%N /\ (KR p+tollL p<=Z.of_N G)%Z /\ (Z.of_N G<=64*p4 (Pnx p))%Z /\ lin3xt2_read.wordOK p G b.
Section Slot.
Variables (n m:nat).
Local Notation ka := (level n).
Hypothesis K : 7<=ka.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit LINE_).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation mk C := (lin3e259_index.markerAt 2 C).
Lemma regA : RegA (P ka). Proof. exact (regA_PL ka 1 ltac:(lia)). Qed.
Lemma mod_four : P ka mod 4=0. Proof. replace (P ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;lia). apply Nat.Div0.mod_mul. Qed.
Lemma early v j c : (forall Q,Q<=c -> RLt ka Q) -> 2<=v -> v<=c -> j=mk v -> lin3e722_price.earlyPrice (P ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due LINE_ ka v) j).
Proof. intros H L1 U ->. exact (lin3h99_price.early_gen ka v ltac:(clear - K;lia) L1 (H v U)). Qed.
Lemma refund_tag : (forall Q,Q<=4*m+11 -> RLt ka Q) -> lin3e715_saved.taggedGap (Pnx (P ka)) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)).
Proof.
 intro H. destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) regA mod_four (early (2*(2*m+4)+1) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T1)
   (early (2*(2*m+4)+2) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T2) (early (2*(2*m+4)+3) (S (S (2*m+4))) _ H ltac:(lia) ltac:(lia) T3)) as Zr.
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as T. rewrite N2Z.id in T. exact T.
Qed.
Lemma refund_big : (forall Q,Q<=4*m+11 -> RLt ka Q) -> rich (P ka) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)).
Proof.
 intros H. apply (@lin3h18_call.refund_rich LINE_ ka (2*m+4) ltac:(clear - K;lia)).
 apply H. lia.
Qed.
Theorem slot_one : (forall Q,Q<=4*m+12 -> RLt ka Q) ->
 exists a b,lin3x03_quiet.cutRow n m 1=(mk (4*m+13),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b=None.
Proof.
 intros Lim. assert (E:lin3x03_quiet.cutRow n m 1=@advance LINE_ ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)))) by reflexivity.
 rewrite lin3x32_rootp.one_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=4*m+11 -> RLt ka Q) by (intros Q HQ;apply Lim;lia).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (early (2*((2*m+4)+2)) ((2*m+4)+2) _ Lim ltac:(lia) ltac:(lia) T4) as (X0 & X1 & _).
 pose proof (proj1 regA) as Rg.
 destruct (lin3f54_fee.hold_fee (P ka) _ _ Rg (refund_tag H) X0 X1) as [(_ & Fu) Fr].
 pose proof (refund_big H) as Rich. pose proof (lin3xu3_num.hold_big (P ka) _ _ Rg Rich X0) as B.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);(clear;lia)|].
 split;[left;eexists;split;[reflexivity|split;[reflexivity|split]]|reflexivity].
 - split;[split;[|exact Fu]|exact Fr]. pose proof (lin3e774_residue.scale_pos (P ka)). clear - B;nia.
 - exact (lin3exk_root.hold_enough _ _ _ Rg Rich X0).
Qed.
Theorem slot_three : (forall Q,Q<=4*m+14 -> RLt ka Q) ->
 exists a b,lin3x03_quiet.cutRow n m 3=(mk (4*m+15),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b<>None.
Proof.
 intro H.
 assert (E:lin3x03_quiet.cutRow n m 3=@advance LINE_ ka (S (S (2*((2*m+4)+2)))) (@advance LINE_ ka (S (2*((2*m+4)+2))) (@advance LINE_ ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3x17_rootq.root_slot n m ltac:(clear - K;lia) H)) as Sl. rewrite E in Sl|-*. clear E. change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (early (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (early (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);lia|].
 split;[right;do 3 eexists;split;[reflexivity|split;[reflexivity|split;[exact Pb|split;[exact Pc|split;[exact Pr|]]]]]|discriminate].
 exact (lin3e776_enough.fee_enough (P ka) _ _ (proj1 regA) (proj1 Pb) (proj1 Pc)).
Qed.
Theorem slot_zero : (forall Q,Q<=4*m+11 -> RLt ka Q) ->
 exists G b,lin3x03_quiet.cutRow n m 0=(mk (4*m+12),G,None,b) /\ evenSlot (P ka) G b /\ b=None.
Proof.
 intros H. destruct (refund_tag H) as ((A1 & A2) & T1). destruct (rich_slot _ _ regA (refund_big H)) as (G0 & Rm).
 exists (@lin3h17_e512_turn.refund LINE_ ka (2*m+4)),(@None N). split;[|split;[split;[exact G0|split;[lia|split;[exact A2|exact T1]]]|reflexivity]].
 assert (Em:mk (4*m+12)=2*m+4+2) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);lia). rewrite Em. reflexivity.
Qed.
Theorem slot_two : (forall Q,Q<=4*m+13 -> RLt ka Q) ->
 exists G b,lin3x03_quiet.cutRow n m 2=(mk (4*m+14),G,None,b) /\ evenSlot (P ka) G b /\ b<>None.
Proof.
 intro H. pose proof (proj1 (lin3x14_rootg.root_slot n m ltac:(clear - K;lia) H)) as Sl. rewrite lin3x14_rootg.root_form in Sl|-*. rewrite (lin3h99_nine.two_adv ka (2*((2*m+4)+2)) (2*(2*m+4)+5) ((2*m+4)+2)) in Sl|-*.
 change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & ((A1 & A2) & T1) & Pb & Ch & Rb).
 destruct (lin3h99_price.tops (2*m+4)) as (T1' & T2 & T3 & T4 & T5).
 pose proof (early (2*(2*m+4)+5) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) T5) as E5.
 pose proof (lin3xt2_even.middle_big _ _ regA E5) as Mb.
 pose proof (proj1 regA) as Rg. pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as Bg. pose proof (lin3e38_sz.n_A _ Rg) as NA.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 1);lia|].
 split;[|discriminate]. split;[|split;[exact Mb|split;[pose proof (lin3f27_link.p4_nonneg (Pnx (P ka)));lia|exact (conj T1 (conj Pb (conj Ch Rb)))]]].
 assert (T0:(0<=tollL (P ka))%Z) by (unfold lin3e227_upper.tollL;(clear - Bg L1 NA U1;lia)). lia.
Qed.
End Slot.
End Mass.
End lin3yb1_mslot.
