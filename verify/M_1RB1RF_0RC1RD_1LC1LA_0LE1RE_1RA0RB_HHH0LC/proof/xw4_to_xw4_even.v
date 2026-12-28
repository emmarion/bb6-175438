(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact
 e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e516_to_e581_gate
 e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xt2_walk exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 h17_to_x17_mark h95_to_xx3_read v07_to_xw2_touch w58_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3xz1_drops.
(* The strips of an even missed date read from the front F1 by either register x0 (lin3xu3_core.f1Read), any floor f (lin3xx3_fit.floorOK).
   room_K1 : a word that fits behind KE fits behind K1, with the same residue.   read_drops1 : the markers stay on K1, the word is lin3v07_marg.short_word; exit K1.
   tail_slot1 : behind a word whose rest is 3, or 1 with the older word next, the slot is read; exit front lin3xw4_read.frontD, the same as from FE.
   low_slot1 : the slot of the strips below AP. *)
Import lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e105_skel lin3f10_guard lin3e723_intro lin3f23_bottom lin3e131_foldw lin3e136_foldv
 lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3b1_jump lin3e39_sz lin3e93_sweep lin3xu3_core.
Local Notation floorOK := lin3xx3_fit.floorOK.
Local Notation floor_le := lin3xx3_fit.floor_le.
Local Opaque p4.
Definition half_floor := lin3xx3_fit.half_floor.
(* If the word fits on KE, moving down one level only gives it more
   room on K1. The amount paid by the word still covers the linear
   error in the upper bound on the fee. *)
Lemma room_K1 P p g r : 976<=P -> P/2<=p -> lin3xv7_num.roomAt P p g r ->
 (Z.of_N g<=64*p4 (Pnx P)+10*Z.of_nat P+20)%Z -> lin3xw8b_num.room_side true P p g r.
Proof.
  intros L Ph (Gb & Gr & Gp) Up.
  assert (J:488<=p /\ P<=2*p+1).
  { assert (488<=P/2) by (apply Nat.div_le_lower_bound;lia).
    pose proof (Nat.div_mod_eq P 2). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). lia. }
  pose proof (lin3xw2_room.need_shift p ltac:(lia)) as Shift.
  pose proof (lin3xw2_room.need_cells true p ltac:(lia)) as N0.
  cbn [lin3xw2_room.needB lin3xw2_room.topB] in N0.
  destruct (lin3w58_band.fzcl_m4 p ltac:(lia)) as (z & Fz & Fl).
  pose proof (lin3e35_kap.LpN_lin (p-1)).
  pose proof (lin3xw8_pick.lp_mono (p-1) p ltac:(lia)).
  unfold lin3xw8b_num.room_side. cbn [lin3xw2_room.needB].
  pose proof (LpN_eq (p-1)) as Lp0. pose proof (LpN_eq p) as Lp1.
  split;[lia|]. split.
  - rewrite <- Gr. unfold rN. f_equal.
    replace (g-lin3e126_foldz.bneedG p)%N with ((g-bnE p)+2*(LpN p-LpN (p-1))*4)%N by lia.
    apply N.Div0.mod_add.
  - pose proof (half_floor P ltac:(lia)) as Fo. pose proof (floor_le _ _ Fo).
    destruct Fo as (_ & _ & _ & Ft). lia.
Qed.
Theorem read_drops1 x0 mg P f m0 ms p G g1 r q s : 976<=P -> floorOK P f -> (Z.of_N g1<=64*p4 (Pnx P)+10*Z.of_nat P+20)%Z -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (q+2*P+6) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros L Fo Up R0 R1 All Hg G0 Ph Sum Rm Q Lim H.
 pose proof (room_K1 P p g1 r L Ph Rm Up) as Paid.
 destruct (lin3xx3_fit.read_dropsB true x0 mg P f m0 ms p G g1 r q s (Nat.le_0_l _)
   Fo R0 R1 All Hg G0 ltac:(destruct Fo as (_ & _ & F & _);lia) Sum Paid Q ltac:(lia) H)
   as (o & l & a & Run & M & D).
 exists o,l,a. rewrite Nat.add_0_r in M. exact (conj Run (conj M D)).
Qed.
Import lin3r_rules lin3e9_unit lin3e35_kap lin3xv7_num lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 AP shortCost LpN.
Lemma rung_up P j g n T : (j<P)%nat -> (1<=n<=P)%nat -> (2<=P)%nat -> (Z.of_N g<=64*lin3e93_sweep.p4 (Pnx P))%Z -> (0<=shortCost (P+(P-n)) n T)%Z ->
 (Z.of_N (lin3xv7_num.restRung g (P-j+(P-n)) n T)<=64*lin3e93_sweep.p4 (Pnx P)+10*Z.of_nat P+20)%Z.
Proof.
 intros J N P2 G C0. unfold lin3xv7_num.restRung.
 destruct (lin3xu9_price.cost_sum (P+(P-n)) n T ltac:(lia)) as (_ & (_ & E0) & _). destruct (lin3xu9_price.cost_sum (P-j+(P-n)) n T ltac:(lia)) as (_ & (E1 & _) & _).
 rewrite (lin3xv7_num.shortE_strip P n T j ltac:(lia) ltac:(lia) P2) in *. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia.
Qed.
Lemma tail_slot1 x0 P mg b (S1:list run->list run) : 976<=P -> x0<=1 -> P mod 4=0 -> lin3e39_sz.ChSz P -> lin3f10_guard.rOK (mg+1) ->
 (forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
  exists o l e,lin3i03_meter.StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (y+2*P+6) (match b with None => 3 | Some _ => 1 end) e /\ forall R,den (S1 R) 0inf=o (den R 0inf)) ->
 match b with None => True | Some gf => lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end -> f1Read x0 P mg (lin3xw4_read.frontD b) (fun R=>S1 (runsB P b R)).
Proof.
 intros Big X01 M4 Ch R1 Rd Wb. apply (exact_read _ x0 (match b with None => 2*P+6 | Some _ => 4*P+12+(1-x0) end));[destruct b;lia|]. intros y s Y Lim Fr. destruct (Rd y s Y Lim Fr) as (o1 & l1 & e1 & Run & M1 & D1).
 destruct b as [gf|];[destruct Wb as (Pb & Rb)|].
 - assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lone_word (mg+1) P (1-x0) (y+2*P+6) e1 gf (Nat.le_sub_l 1 x0) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run (lin3i03_meter.vitemVM_ok _ _ _ It))|]. split.
   + replace (1-(1-x0)) with x0 in End by (clear - X01;lia). replace (y+(4*P+12+(1-x0))) with (y+2*P+6+(1-x0)+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - exists o1,l1,e1. split;[exact Run|]. split;[|exact D1]. replace (y+(2*P+6)) with (y+2*P+6) by lia. exact M1.
Qed.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
Theorem low_read1 x0 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xx7_read.roomFor P j x g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xx7_read.low_facts P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On) as Fa. pose proof (proj1 Rg) as Big. unfold lin3xx7_read.roomFor in Rm.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(clear - Big;lia) ltac:(clear - H2 J;lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-j+(P-n)+n+3) with (S (2*P+2-j)) by (clear - Big H2 J N;lia).
 exact (read_drops1 x0 mg P (P/2) m0 ms (2*P+2-j) _ _ r y s Big (half_floor P ltac:(clear - Big;lia)) ltac:(exact (rung_up P j g n T ltac:(clear - H2 J;lia) N ltac:(clear - Big;lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(clear;lia));(clear - Big H J2;lia)) ltac:(rewrite Lm;(clear - Big H2 J;lia)) Rs Y Lim Fr).
Qed.
Theorem low_slot1 x0 mg g b : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_read.lowRead P j x g b -> f1Read x0 P mg (lin3xw4_read.frontD b) (fun R=>cascadeBack P j x g (runsB P b R)).
Proof.
 intros X01 R0 R1 (Gu & Rd). apply (tail_slot1 x0 P mg b (cascadeBack P j x g) (proj1 Rg) X01 M4 Ch R1);[|destruct b;[exact (proj2 Rd)|exact Logic.I]]. intros y s Y Lim Fr.
 destruct b as [gf|];[exact (low_read1 x0 mg g 1 y s ltac:(clear;lia) Gu (proj1 Rd) R0 R1 Y Lim Fr)|exact (low_read1 x0 mg g 3 y s ltac:(clear;
 lia) Gu Rd R0 R1 Y Lim Fr)].
Qed.
End Low.
End lin3xz1_drops.

Module lin3xz1_read1.
(* The slot of a missed (leaning) row read from the front F1 (K1) by either register x0 <= 1 (lin3xu3_core.at0: 0 the child, 1 pinch, fold and line), any floor f of the markers.
   first_train1 : markers and a train, K1 -> KE;   fee_train1 : the fee's train, KE -> KV;   two_trains1 : both;   word_end1, word_endV : the older word behind KE, behind KV;
   lean_one     : the whole slot; exit front front1 (None,None -> FE; fee -> FV; word, both -> F1).  Needed when no layer lies between the saved gaps and the slot (date + 1 = last date). *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e714_reserve lin3e714_step
 lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3i03_meter lin3xv4_read lin3xu3_core.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4 BQ.
Definition front1 (a b:option N) : front := match a,b with None,None => FE | Some _,None => FV | _,_ => F1 end.
Lemma marks_h r X V h gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X K1 h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X K1 h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length lin3exi_bottom.endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   assert (Z0:(mkGc K1 b q<=Z.of_N g)%Z) by (pose proof (BQ_ge q);unfold mkGc;destruct b as [|[|[|[|[|b]]]]];lia).
   destruct (bank_marker r X K1 h q b s g R ltac:(lia) Y Q ltac:(discriminate) M Z0 ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Co;cbn [length];lia) D) as (e & E1 & D1).
   exists e. cbn [vtrain length lin3exi_bottom.endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
Section Train.
Variables (x0 P f:nat).
Hypothesis X01 : x0<=1.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Theorem first_train1 K (g0:N) gs (r0:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> length (g0::gs)+K<=4*P -> fitF P f r0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KE x0 (q+(length (g0::gs)+K+3-x0)) (rN r0) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) T)) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). clear Fl2.
 intros Fit Last Kb Sum Rf O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum|-*. assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 inversion_clear Fit as [|? ? F0 Fg]. unfold lin3xx3_fit.fitF in F0,Rf. fold C in F0,Rf.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) K1 (1-x0) (S q) (rN g0) a).
 { pose proof (lift_any mg (p4 P) C K1 (1-x0) q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 (1-x0) q 3 s g0 R ltac:(lia) X1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (marks_h (mg+1) (p4 C) (p4 f) (1-x0) gs R X1 ltac:(clear - C Hf Mono;lia) ltac:(eapply Forall_impl;[|exact Fg];intros z Hz;exact Hz) (S q) (rN g0) a ltac:(clear - Q64;lia)
   ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - J Kb Sum;lia)) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C K1 (1-x0) K R ltac:(unfold C,Pnx;(clear - Big;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big Kb;lia)) (S q+length gs) s1 ltac:(clear - Q64;lia) ltac:(clear - C LC Lim Sum;lia) H1) as (s2 & E2 & H2).
 set (b:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+b) in H2 by (unfold b;lia). pose proof (Cost b ltac:(unfold b;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 (1-x0) (q+b) s2 r0 KE x0 (3+(q+b)-x0) R ltac:(clear - C C2 Hf Mono b;lia) X1 ltac:(clear - Kb Q64 b;lia) ltac:(discriminate) H2 ltac:(clear - C C2 Rf b;lia) ltac:(clear - C Rf;lia) ltac:(destruct x0 as [|[|x']];[reflexivity|reflexivity|exfalso;clear -X01;lia])) as (s3 & E3 & H3).
 replace (3+(q+b)-x0) with (q+(b+3-x0)) in H3 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 do 2 eexists. exists s3. split;[exact (fullM_motion _ _ _ _ Y1)|]. split;[exact H3|].
 intro T. rewrite (view_unit (g0::gs) K r0 _ ltac:(clear - Kb;lia)). reflexivity.
Qed.
(* the fee's train behind a register on KE *)
Theorem fee_train1 n (fee:N) mg q s : f+1<=n<=P -> fitF P f fee -> rOK mg -> 64<=q -> q+(2*P+12)<=limit P -> margin mg (p4 (Pnx P)) KE x0 q 2 s ->
 exists o l e,StepM s o l e /\ margin mg (p4 (Pnx P)) KV x0 (q+n+3) (rN fee) e /\ forall T,den (runsA n (Some fee) T) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). clear Fl2.
 intros Nb Fe O1 Q Lim H3. set (C:=Pnx P) in *. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=2*P+12 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. unfold lin3xx3_fit.fitF in Fe. fold C in Fe.
 pose proof (Cost n ltac:(lia)) as C5.
 destruct (scale_six mg C KE x0 n R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) q s ltac:(lia) ltac:(lia) H3) as (s4 & E4 & H4).
 destruct (bank_end mg (p4 C) KE x0 (q+n) s4 fee KV x0 (3+(q+n)) R ltac:(clear - C C5 Hf Mono;lia) X1 ltac:(clear - Fl1 Nb Q;lia) ltac:(discriminate) H4 ltac:(clear - C C5 Fe;lia) ltac:(clear - C Fe;lia) eq_refl) as (s5 & E5 & H5).
 replace (3+(q+n)) with (q+n+3) in H5 by lia.
 assert (Y2:vobj s (OA ([]++dtsN n) fee)=Some s5) by (cbn [vobj app];rewrite E4;exact E5).
 do 2 eexists. exists s5. split;[exact (fullM_motion _ _ _ _ Y2)|]. split;[exact H5|].
 intro T. change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
Theorem two_trains1 K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x0 (q+2*P+8-x0) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & _). intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H.
 destruct (first_train1 K g0 gs r0 mg q s Fit Last Kb ltac:(lia) Rf O0 O1 Q Lim H) as (o1 & l1 & s1 & S1 & M1 & D1). rewrite Rr in M1.
 destruct (fee_train1 n fee (mg+1) (q+(length (g0::gs)+K+3-x0)) s1 Nb Fe O1 ltac:(unfold Pnx in Q;(clear - Big Nb Q Sum X01;lia)) ltac:(clear - Big Fl1 Lim Nb Sum;lia) M1) as (o2 & l2 & s2 & S2 & M2 & D2).
 do 2 eexists. exists s2. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split;[replace (q+2*P+8-x0) with (q+(length (g0::gs)+K+3-x0)+n+3) by lia;exact M2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
(* the older word behind KE and behind KV *)
Lemma word_end1 mg b r q s : 976<=P -> P mod 4=0 -> rOK (mg+1) -> lin3xv4_read.wordAt P r b -> Z.to_nat (mg+1-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P -> margin (mg+1) (p4 (Pnx P)) KE x0 q r s ->
 exists o l e y,StepM s o l e /\ at0 x0 (mg+1) (Pnx P) (match b with None => FE | Some _ => F1 end) y e /\ q<=y<=q+2*P+6 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros L D4 R1 W Lq Lim M. destruct b as [sv|];cbn [lin3xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb).
   assert (E:exists e y,lin3e136_foldv.vitemV s (lin3e731_render.Bword P sv)=Some e /\ at0 x0 (mg+1) (Pnx P) F1 y e /\ q<=y<=q+2*P+6).
   { destruct (lin3v23_word.word_from_E x0 (mg+1) P sv q s X01 R1 ltac:(lia) D4 Pb Ch Rb Lq Lim M) as (e & X & F). exists e,(q+2*P+5+x0). split;[exact X|]. split;[|clear -X01;lia].
     clear -F X01. destruct x0 as [|[|x']];[exact F|exact F|exfalso;lia]. }
   destruct E as (e & y & X & F & Y). do 2 eexists. exists e,y. split;[exact (vitemVM_ok _ _ _ X)|]. split;[exact F|]. split;[exact Y|]. intro T. rewrite lin3f23_bottom.frozen_rear. reflexivity.
 - subst r. do 2 eexists. exists s,q. split;[exact (nilX s)|]. split;[clear -M X01;destruct x0 as [|[|x']];[exact M|exact M|exfalso;lia]|]. split;[lia|reflexivity].
Qed.
Lemma word_endV mg b r q s : 976<=P -> rOK (mg+1) -> lin3xv4_read.wordAt P r b -> 65<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV x0 q r s ->
 exists o l e y,StepM s o l e /\ at0 x0 (mg+1) (Pnx P) (match b with None => FV | Some _ => F1 end) y e /\ q<=y<=q+2*P+4 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros L R1 W Lq Lim M. destruct b as [sv|];cbn [lin3xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 sv (mg+1) q s Ch Pb Rb R1 Lq ltac:(unfold lin3e723_train.wideEnough;lia) M) as (o & l & e & S0 & M0 & D).
   exists o,l,e,(q+(2*P+3+x0)). split;[exact S0|]. split;[destruct x0;exact M0|]. split;[lia|exact D].
 - subst r. do 2 eexists. exists s,q. split;[exact (nilX s)|]. split;[clear -M X01;destruct x0 as [|[|x']];[exact M|exact M|exfalso;lia]|]. split;[lia|reflexivity].
Qed.
(* The lean rear from F1; its marks and its rest are premises (two bands give them) *)
Theorem lean_one K x G mg a b : let g:=Z.to_N (Z.of_N G-4*(lin3e227_upper.tollL P-x)-12) in 976<=P -> P mod 4=0 -> 1<=K<P -> Forall (fitF P f) (sixGap P::lin3xt2_read.tailGs P K x) -> length (lin3xt2_read.tailGs P K x)=P-K+1 -> (forall b0,endRes b0 (lin3xt2_read.tailGs P K x)=2) ->
 fitF P f g -> rN g=rN G -> rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> f1Read x0 P mg (front1 a b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)).
Proof.
 intros g Big D4 KP Fl Ll Lr Rf Rr R0 R1 W q s Q Lim0 H. assert (Lim:q+4*P+13<=limit P) by lia. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;(clear - Big F2 KP;lia)).
 destruct (first_train1 K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q Lim H) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3-x0)) with (q+P+5-x0) in Mg by (clear - Big KP Q X01;lia).
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (fee_train1 P y (mg+1) (q+P+5-x0) e ltac:(clear - Big F2 KP;lia) ltac:(unfold lin3xx3_fit.fitF;(clear - Hh KP Yr;lia)) R1 ltac:(clear - Big KP Q X01;lia) ltac:(clear - Big KP Lim Q;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (word_endV mg b (rN y) (q+P+5-x0+P+3) e2 Big R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (StepM_trans _ _ _ _ _ _ _ Run (StepM_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[destruct b;exact M3|]. split;[lia|]. split;[lia|].
   intro T. cbv beta. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (word_end1 mg b (rN G) (q+P+5-x0) e Big D4 R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (StepM_trans _ _ _ _ _ _ _ Run Run3)|]. split;[destruct b;exact M3|]. split;[lia|]. split;[lia|].
   intro T. cbv beta. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Train.
End lin3xz1_read1.

Module lin3zg_row.
(* A row (d,r) at a date x whose price is below the toll.  rowCore is what the date records of the single files have in common (rowAt and lin3zg_deck.deckBase).
   marks, old_intact : the ledger below the half marker;  keep_x : the visits up to the deadline;  phase, row_mod : the date modulo four, the price modulo four
   Lean : the price past AP : what the drop costs (drop_nums) and that the lean leaves a slot that both readings take (slot_ok) *)
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e594_prefix lin3e716_iter lin3e725_tag lin3f27_link lin3e93_sweep lin3i42_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque valueAt p4.
Local Transparent savedCount.
Definition rowCore d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ (dM d<y)%Z /\ (0<=y)%Z /\ (y<tollL P)%Z.
Lemma half_le x : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms P : lin3e42_fast.RegA P -> (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof. intros (R & _). split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))]. Qed.
Lemma toll_of P y : lin3e42_fast.RegA P -> (100*y<=1066*4^Z.of_nat P)%Z -> (y<tollL P)%Z.
Proof. intros R B. destruct (forms P R) as (_ & T & S0). lia. Qed.
Section Row.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : rowCore d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma ready m : lin3e729_row.readyRow d r i x m.
Proof. pose proof H as (_ & _ & _ & Rd & _). intros _. exact (Rd (Nat.lt_succ_diag_r x)). Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & _ & X12 & _ & A & B). destruct (ready (S x) ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct (forms _ (proj1 H)) as (Fa & Ft & S0).
 pose proof (half_le x) as Hx.
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. clear - B Fa Ft O S0 T;lia.
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof (half_le x) as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. lia.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Lemma token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
Lemma keep_x a : canKeep d r (S x+a) (savedCount d r (S x) (x/2) a).
Proof.
 pose proof H as (_ & _ & _ & _ & _ & Lo & _). destruct (ready (S x) ltac:(lia)) as (V & L & Rp & Du & _ & Mk).
 exact (lin3e766_growth.restart_visits d r i x V L Rp Du Mk Lo a).
Qed.
Section Lean.
Hypothesis Past : (AP P<y)%Z.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. pose proof (proj1 (proj1 (proj1 H))) as Bg. destruct (forms _ (proj1 H)) as (A & T & S0). lia. Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & Tl). destruct (ready (S x) ltac:(lia)) as (_ & _ & _ & _ & Li & Mk).
 destruct (proj2 (lin3e695_drop.aligned_drop d y Li (Mk x (x/2) (le_n _) (le_n _)) (conj Past Tl))) as (B1 & B2 & _). exact (conj B1 B2).
Qed.
Lemma over_of : (867*4^Z.of_nat P<=100*y)%Z -> (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro A. pose proof (proj1 (proj1 H)) as R. destruct (forms _ (proj1 H)) as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Hypothesis Ev0 : x mod 2=0 -> (867*4^Z.of_nat P<=100*y)%Z.
Hypothesis Early : forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
(* Both readings use the same remaining gap and slot. The two fronts describe the exits on the even and odd sides. *)
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=match x mod 4 with 1 | 2 => FV | _ => F1 end /\ lin3xz1_read1.front1 a b=match x mod 4 with 1 => FE | 2 => FV | _ => F1 end.
Proof.
 pose proof H as (R & Pl & _ & _ & X12 & _ & _ & Tl). pose proof Ev0 as Ev. destruct (ready (S x) ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 destruct (forms _ (proj1 H)) as (Fa & Ft & S0). pose proof (conj Past Tl) as (By & By').
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _ & _ & Sx).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by (clear - Big;lia). apply Z.pow_le_mono_r;unfold Pnx;(clear - Big Ft;lia). }
 pose proof (p4_eq P) as E4. rewrite <-Ew. rewrite <-E4 in *.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. pose proof (lin3i09_fee.fields_none d r j) as E. rewrite <-Es in E. rewrite E in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as ((A1 & A2) & _). destruct A1 as (A3 & A4).
   split;[lia|]. split;[exact A2|]. rewrite Em. split;reflexivity.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;(clear;lia)). lia. }
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+1) with ((5+2*j)*2) by (clear;lia);apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   split;[lia|]. split;[|rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[exact A3|exact Rn].
 - pose proof (lin3i09_fee.fields_word d r j) as E. cbv zeta in E. rewrite <-Es in E.
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;(clear - Es X12;lia)).
   pose proof (lin3xt2_even.middle_big P _ R Eb) as Mb. pose proof (lin3e735_fee.middle_price P _ R D4 Eb) as (Mc & _).
   rewrite E in Bg,Fb|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (A3 & A4) & A5 & A6 & A7).
   pose proof (lin3e38_sz.KR_R _ Rs) as K1. pose proof (lin3e38_sz.L_A _ Rs) as L1.
   rewrite <-E4 in L1. split;[change (lin3h24_two.ownOf P) with (lin3e735_fee.middleFee P);lia|].
   split;[exact (conj A4 (conj A5 (conj A6 A7)))|rewrite Em;split;reflexivity].
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+3) with ((6+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6 & A7)).
   split;[lia|]. split;[|rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[lia|exact (conj A4 (conj A5 (conj A6 A7)))].
Qed.
End Lean.
End Row.
End lin3zg_row.

Module lin3xw4_even.
(* A row at an even date x with an unpaid price, any price up to 10.66 X.  The price is a variable; what each band adds is how its visit falls.
   rowAt, evenRow : the premises; no last date, no slot marker, no strip.  rowAt True is enough for the layers; the fee asks x even and paid prices before x
   layers : the later dates keep marker 0
   slot_fee  : what the row pays into the slot at a date 2 or 0 mod 4 (feeOK)
   fall_fee : after any fallen register (lin3xw3_fall.fallen) the fee fits
   high_slot, low_slot  : the two sources of a slot: landing past AP, or price at most AP *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e594_prefix lin3e725_tag lin3f27_link lin3e93_sweep lin3i42_link.
Local Notation AP := lin3e9_unit.AP.
Local Opaque p4.
Definition rowAt (E:Prop) d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\
 (dM d<y)%Z /\ (0<=y)%Z /\ (100*y<=1066*X)%Z /\ E.
Definition evenRow d r (x i:nat) : Prop := rowAt (x mod 2=0 /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a))) d r x i.
Definition evenFront (x:nat) : lin3f27_link.front := match x mod 4 with 2 => lin3f27_link.F1 | _ => lin3f27_link.FV end.
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Lemma ap_pos P : lin3e38_sz.RegSz P -> (0<=AP P)%Z.
Proof. intro R. pose proof (lin3h78_wide.ap_form _ R). pose proof (lin3w11_rows.size_pow _ (proj1 R)). lia. Qed.
Section Even.
Context {E:Prop}.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : rowAt E d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Definition feeOK (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(scale P*scale P)<=Z.of_N g)%Z /\ rN g=3
 | Some gf => (exists b0 c0,g=lin3e271_full.train_cost P b0 c0 /\ lin3e722_price.earlyPrice P b0 /\ lin3e722_price.earlyPrice P c0) /\ rN g=1 /\ (scale P<=Z.of_N g)%Z /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Lemma core : lin3zg_row.rowCore d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (lin3zg_row.toll_of _ _ A1 A8)))))))). Qed.
Lemma high_slot : dh d<=P-1 -> lin3xw4_visit.landing P y -> exists a b G,lin3xu2_core.highSlot P y a b G.
Proof.
 intros Hw Ld. pose proof (lin3zg_row.old_intact d r x i core) as Old.
 pose proof H as (_ & _ & _ & _ & X12 & _). destruct (lin3zg_row.ready d r x i core (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xw4_visit.row_scan d r x V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xu2_row.enter_row d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & G & _ & _ & Sl & _).
 rewrite LP in Sl. exists a,b,G. exact Sl.
Qed.
Lemma low_slot : dh d<=P-1 -> (y<=AP P)%Z -> exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof.
 intros Hw Ld. pose proof (lin3zg_row.old_intact d r x i core) as Old.
 pose proof H as (_ & _ & _ & _ & X12 & _). destruct (lin3zg_row.ready d r x i core (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xx7_strip.row_scan d r x V Rp Du Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xd0_row.cross_short d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & _ & E0 & CD & _).
 rewrite LP in CD. exists (lin3e15_ucls.ue (dcl d)),a,b. exact (conj E0 CD).
Qed.
End Even.
Notation token_big := lin3zg_row.token_big (only parsing).
Notation forms d r x i H := (lin3zg_row.forms (lin3e41_tow.dP d) (proj1 (core d r x i H))) (only parsing).
Notation ready d r x i H := (lin3zg_row.ready d r x i (core d r x i H)) (only parsing).
Notation old_intact d r x i H := (lin3zg_row.old_intact d r x i (core d r x i H)) (only parsing).
Notation phase d r x i H := (lin3zg_row.phase d r x i (core d r x i H)) (only parsing).
Notation row_mod d r x i H := (lin3zg_row.row_mod d r x i (core d r x i H)) (only parsing).
Section Fee.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : evenRow d r x i.
(* the slot at date t + 3 : the fee, the older word, and that the visit is paid *)
Local Notation P := (dP d).
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation fee := (lin3e271_full.train_cost P (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t)))).
Theorem fee_third : x=t+3 -> exists j gf,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some fee,Some gf) /\ lin3e776_enough.enoughSlot P fee /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof.
 intro E1. pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & _ & Early). destruct (ready d r x i H (S x) ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (lin3w12_rowg.slot_any d r (lin3e565_tail.thirdLength x) 3 x RA D4 L2 (le_n _) E1 Early) as (Bg & _).
 rewrite (lin3e768_prior.phase_three d r x E1) in Bg|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (_ & A5 & A6' & A7)).
 do 2 eexists. split;[reflexivity|]. split;[|exact (conj A5 A7)].
 exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 (Early (S t) ltac:(lia))) (proj1 (Early (S (S t)) ltac:(lia)))).
Qed.
Theorem slot_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ feeOK d g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & Ev & Early). destruct ((ready d r x i H) (S x) ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (phase d r x i H) as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x RA D4 L2 S3 Es Early) as (Bg & Fb).
 assert (Sq:(exists A,A=lin3e774_residue.scale P /\ 1000000<=A)%Z) by (eexists;split;[reflexivity|exact (lin3e38_sz.A_big P Rg)]). destruct Sq as (A & EA & A6).
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P),<-EA in Hf.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 1);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r j)).
   { apply ((token_big d) _ Rg). apply (lin3i49_form.token_row d r j RA D4 L2). intros a Ha. apply Early. lia. }
   destruct (Early (lin3e565_seed.thirdDate j) ltac:(unfold lin3e565_seed.thirdDate in *;lia)) as (Q0 & _).
   do 3 eexists. split;[reflexivity|]. assert (Sf:lin3e767_fund.slotFee d r x=lin3e288_reserve.hold P (lin3e566_stream.rowGap d r j) (lin3e570_row.rowPrice d r (lin3e565_seed.thirdDate j))) by (rewrite <-Ej;reflexivity). rewrite Sf in A3,Rn|-*.
   split;[exact (lin3exk_root.hold_enough P _ _ Rg Rc Q0)|]. split;[|rewrite Em;reflexivity].
   split;[exact (proj2 A3)|]. split;[|exact Rn]. pose proof (lin3xu3_num.hold_big P _ _ Rg Rc Q0) as Hb. rewrite <-EA in Hb|-*. nia.
 - exfalso. unfold lin3e565_seed.thirdDate in Es. pose proof (Nat.div_mod_eq x 2). lia.
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   assert (Ej:lin3e565_tail.thirdLength x=j) by (apply (lin3w01_ties.len_of x j 3);[lia|unfold lin3e565_seed.thirdDate in Es;lia]).
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6' & A7)).
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   assert (Ec:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (S (lin3e565_seed.thirdDate j))))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   do 3 eexists. split;[reflexivity|]. rewrite Ej in *.
   split;[exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 Eb) (proj1 Ec))|]. split;[|rewrite Em;reflexivity].
   split;[lia|]. split;[do 2 eexists;split;[reflexivity|exact (conj Eb Ec)]|]. split;[exact A4|]. split;[rewrite (lin3xv7_root.p4_scale P) in A3;(clear - A3;lia)|exact (conj A5 A7)].
Qed.
End Fee.
Section Reads.
Variables (d:ldat) (r:Z) (x i f j q n:nat) (ls:list Z) (T v:Z) (back:nat->Z->N->list run->list run).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Hypothesis H : evenRow d r x i.
Hypothesis F : lin3xw3_fall.fallen P f j y ls q n T v.
Hypothesis Rz : x mod 4=2 \/ (150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P j y)<=3999*scale P)%Z.
Theorem fall_fee : exists js g b,lin3e729_caller.returnFields d r x=(js,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ lin3xw3_fall.feeRoom P n T g b /\ lin3xw3_fall.frontD b=evenFront x.
Proof.
 destruct (slot_fee d r x i H) as (js & g & b & Fl & Fe & (Gu & Ok) & Em). exists js,g,b. split;[exact Fl|]. split;[exact Fe|]. unfold evenFront. rewrite <-Em. split;[|destruct b;reflexivity].
 split;[exact Gu|]. destruct b as [gf|].
 - destruct Ok as ((b0 & c0 & -> & Eb & Ec) & _ & _ & Pb & Rb). split;[|exact (conj Pb Rb)]. apply (lin3xw3_fall.fall_zero P f j y ls q n T v F b0 c0 (proj1 H) Eb Ec). destruct Rz as [Z2|Z0];[exfalso;change (0=x mod 4) in Em;clear -Z2 Em;lia|exact Z0].
 - exact (lin3xw3_fall.fall_two P f j y ls q n T v F g (proj1 Ok) Gu (proj2 Ok)).
Qed.
End Reads.
End lin3xw4_even.
