(* lin3xz1_far (stage lin3xz1; written by work/lin3xz1/gen8.py from lin3xz4_read, lin3xz4_row, lin3xz1_read1): THE MISSED ROW ONE SHORT OF ITS DEADLINE, PRICED FROM 8.67 X TO 8 L_f UNDER THE TOLL, any row.
   farDate d r x i f : lin3xz4_row.highDate at the deadline S x, without S x < m and without marker 0 before the deadline; f any floor (lin3xx3_fit.floorOK).
   far_read (FE / KV), far_read1 (F1), far_visit, far_walk, far_raised, as in lin3xz1_miss.  No level cap, no width, no test. *)
From L3 Require lin3xz1_read1 lin3xz1_walk lin3xz1_miss lin3xz4_read lin3xz4_row.
From L3 Require lin3xx7_law lin3xv4_read lin3xt2_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3ya8_z_xu3_core lin3xx3_fit lin3xx3_fall lin3e38_sz lin3k_phi lin3e108_end lin3e111_int lin3e723_train lin3e723_intro lin3xs6_z_e734_frozen lin3e39_sz lin3xs6_z_v13_slot lin3xe3_bottom lin3xs6_z_xe3_bottom lin3exi_bottom lin3ya8_z_exi_bottom lin3e108_l1 lin3e24_law lin3xt2_walk lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation Lp := lin3k_phi.Lp.
Local Notation endRes := lin3exi_bottom.endRes.
Section Read.
Variables (P f K:nat) (x:Z) (G:N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation t := (Z.to_N (3*D+14)).
Local Notation leadU := (lin3exi_bottom.leadU P K x).
Local Notation tailGs := (lin3xt2_read.tailGs P K x).
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Gg0 : (p4 (P-10)<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Lemma tail_ok : Forall (fun h=>(p4 f<=Z.of_N h<=64*p4 (Pnx P))%Z) (sixGap P::tailGs) /\ length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 destruct (lin3xx3_fall.lead_fit P f K x Fo Rg0 Hi HiF KP Dk) as (Fl & _ & _). split;[exact Fl|].
 unfold lin3xt2_read.tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
Lemma rest_low : (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Proof.
 pose proof (p4_nonneg (P-10)) as N0. pose proof Fo as (_ & _ & F2 & _). pose proof (Nat.Div0.mul_div_le P 2) as H2.
 assert (M:(p4 f<=p4 (P-10))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia). rewrite Z2N.id by lia. lia.
Qed.
Lemma rest_res : rN g=rN G.
Proof.
 pose proof (p4_nonneg (P-10)) as N0.
 unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
 replace (Z.of_N G-4*D-12)%Z with (Z.of_N G+(-D-3)*4)%Z by ring. apply Z_mod_plus_full.
Qed.
Lemma shape a b T : trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns leadU (runsA K (Some g) (runsA P a (runsB P b T))).
Proof. reflexivity. Qed.
Theorem read_lead1F mg q s : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P -> stateG mg P (F1,3) q s ->
 exists e,vobj s (OA (leadU++dtsN K) g)=Some e /\ margin (mg+1) (p4 (Pnx P)) KE 1 (q+P+4) (rN G) e.
Proof.
 intros R0 R1 Q Lim H. set (C:=Pnx P) in *.
 destruct tail_ok as (Fl0 & Ll & Lr). pose proof (Forall_inv Fl0) as S1. pose proof (Forall_inv_tail Fl0) as Fl. pose proof rest_low as Gg. pose proof rest_res as Rg. pose proof (lin3xx3_fit.floor_le P f Fo) as FL.
 fold C in Gg,S1,Fl. set (gg:=g) in *. set (w:=p4 f) in *. assert (W0:(0<=w)%Z) by (unfold w;apply p4_nonneg).
 assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold C,Pnx;lia).
 assert (Y1:(64<=p4 C)%Z) by exact (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)).
 assert (Cost:forall j,j<=3*P+12 -> (BQ (q+j)<=w)%Z).
 { intros j J. exact (lin3xx3_fit.cost_f P f (q+j) Fo ltac:(lia)). }
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as LC.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (Cost 1 ltac:(lia)) as C1. rewrite Nat.add_1_r in C1.
 assert (Mk:exists a,vmk s (sixGap P)=Some a /\ margin (mg+1) (p4 C) K1 0 (S q) 2 a).
 { unfold stateG in H;cbn [fst snd fK sH] in H.
   pose proof (lift_any mg (p4 P) C K1 0 q 3 s R0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   destruct (bank_marker (mg+1) (p4 C) K1 0 q 3 s (sixGap P) R ltac:(lia) Y1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
   unfold sixGap in V. rewrite lin3e111_int.six_res in V. exists a. exact (conj E V). }
 destruct Mk as (a & E0 & H0).
 destruct (lin3xz1_read1.marks_K1 (mg+1) (p4 C) w tailGs R Y1 ltac:(lia)
   Fl (S q) 2 a ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Cost;lia) H0) as (s1 & E1 & H1).
 rewrite Ll,Lr in H1.
 destruct (scale_six (mg+1) C K1 0 K R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) (S q+(P-K+1)) s1 ltac:(lia) ltac:(lia) H1) as (s2 & E2 & H2).
 replace (S q+(P-K+1)+K) with (q+(P+2)) in H2 by lia. pose proof (Cost (P+2) ltac:(lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 0 (q+(P+2)) s2 gg KE 1 (2+(q+(P+2))) R ltac:(lia) Y1 ltac:(lia) ltac:(discriminate) H2 ltac:(lia) ltac:(lia) eq_refl) as (s3 & E3 & H3).
 rewrite Rg in H3. replace (2+(q+(P+2))) with (q+P+4) in H3 by lia.
 exists s3. split;[|exact H3]. unfold lin3exi_bottom.leadU. fold tailGs. cbn [vobj app vtrain]. rewrite E0,vtrain_app,E1,E2. exact E3.
Qed.
Theorem read_lean1F mg a b q s : P mod 4=0 -> rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (F1,3) q s ->
 exists obj len e,StepM s obj len e /\ stateG (mg+1) (Pnx P) (lin3xz1_read1.front1 a b,3) (q+lin3xz1_read1.grow1 P a b) e /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=obj (den T 0inf).
Proof.
 intros D4 R0 R1 W Q Lim H. destruct (read_lead1F mg q s R0 R1 Q ltac:(lia) H) as (e & O & M).
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in *.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in M.
   destruct (lin3xz1_read1.read_fee1 P K G Big KP mg y q e R1 Yr Q ltac:(lia) M) as (fz & O2 & M2).
   destruct (lin3ya8_z_xv4_read.word_end P K G Big KP mg b (rN y) (q+2*P+7) fz R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O2) Run))|].
   split;[destruct b;cbn [lin3xz1_read1.front1 lin3xz1_read1.grow1 lin3xv4_read.frontL] in *;match goal with |- stateG _ _ _ ?a _ => match type of At with stateG _ _ _ ?b _ => replace a with b by lia end end;exact At|].
   intro T. rewrite (lin3ya8_z_xv4_read.shape P K x G),(view_unit leadU K g _ ltac:(lia)).
   change (runsA P (Some y) (runsB P b T)) with (trailRuns [] (runsA P (Some y) (runsB P b T))).
   rewrite (view_unit [] P y _ ltac:(lia)),Dn. reflexivity.
 - destruct (lin3xz1_read1.word_end1 P K G Big KP mg b (rN G) (q+P+4) e ltac:(lia) D4 R1 W ltac:(lia) ltac:(lia) M) as (o3 & l3 & e3 & Run & At & Dn).
   do 2 eexists. exists e3. split;[exact (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) Run)|].
   split;[destruct b;cbn [lin3xz1_read1.front1 lin3xz1_read1.grow1] in *;match goal with |- stateG _ _ _ ?a _ => match type of At with stateG _ _ _ ?b _ => replace a with b by lia end end;exact At|].
   intro T. rewrite (lin3ya8_z_xv4_read.shape P K x G),(view_unit leadU K g _ ltac:(lia)). cbn [runsA]. rewrite Dn. reflexivity.
Qed.
End Read.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xv4_link lin3xy4_walk lin3xx7_law lin3xz4_read lin3xx3_fit lin3b1_jump lin3e42_fast lin3e729_row lin3e318_three lin3exv_edge lin3e716_turn lin3e666_tail lin3e674_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Definition farDate d r (x i f:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (867*X<=100*y)%Z /\ (y+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z /\ lin3xx3_fit.floorOK P f /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Section Far.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : farDate d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Lemma half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma band : (AP P<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct forms as (Fa & T & S0). pose proof (lin3e17_law.LpN_Z f) as Lh. assert (F0:(4<=4^Z.of_nat (S f))%Z) by (change 4%Z with (4^1)%Z at 1;apply Z.pow_le_mono_r;lia). lia. Qed.
Lemma even_over : (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _). destruct forms as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. pose proof band as B. pose proof (proj1 (proj1 (proj1 H))) as Bg. destruct forms as (A & T & S0). lia. Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof.
 destruct H as (_ & _ & _ & Rd & Jm & _). destruct (Rd ltac:(lia)) as (_ & _ & _ & _ & Li & Mk).
 destruct (proj2 (lin3e695_drop.aligned_drop d y Li (Mk x (x/2) (le_n _) (le_n _)) band)) as (B1 & B2 & _). exact (conj B1 B2).
Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & Rd & Jm & X12 & _ & A & B & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct forms as (Fa & Ft & S0). pose proof band as Bd.
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3ya8_z_xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=lin3xv4_link.leanFront x /\ lin3xz1_read1.front1 a b=lin3xz1_miss.missF1 x.
Proof.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & Ev & _ & _ & Early & _). destruct (Rd ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 destruct forms as (Fa & Ft & S0). pose proof band as (By & By').
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _ & _ & Sx).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold Pnx;lia. }
 pose proof (p4_eq P) as E4. rewrite <-Ew. rewrite <-E4 in *.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as E. rewrite Nat.add_0_r,<-Es,lin3i41_prices.fields_none in E. rewrite E in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as ((A1 & A2) & _). destruct A1 as (A3 & A4).
   split;[lia|]. split;[exact A2|]. unfold lin3xv4_link.leanFront,lin3xz1_miss.missF1. rewrite Em. split;reflexivity.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+1) with ((5+2*j)*2) by lia;apply Nat.Div0.mod_mul).
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   split;[lia|]. split;[|unfold lin3xv4_link.leanFront,lin3xz1_miss.missF1;rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[exact A3|exact Rn].
 - pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as E. rewrite <-Es,(lin3i41_prices.fields_word d r j L2) in E.
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   pose proof (lin3xt2_even.middle_big P _ R Eb) as Mb. pose proof (lin3e735_fee.middle_price P _ R D4 Eb) as (Mc & _).
   rewrite E in Bg,Fb|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (A3 & A4) & A5 & A6 & A7).
   pose proof (lin3e38_sz.KR_R _ Rs) as K1. pose proof (lin3e38_sz.UK_R _ Rs) as U1. pose proof (lin3e38_sz.L_A _ Rs) as L1.
   rewrite <-E4 in L1. split;[change (lin3h24_two.ownOf P) with (lin3e735_fee.middleFee P);lia|].
   split;[exact (conj A4 (conj A5 (conj A6 A7)))|unfold lin3xv4_link.leanFront,lin3xz1_miss.missF1;rewrite Em;split;reflexivity].
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+3) with ((6+2*j)*2) by lia;apply Nat.Div0.mod_mul).
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6 & A7)).
   split;[lia|]. split;[|unfold lin3xv4_link.leanFront,lin3xz1_miss.missF1;rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[lia|exact (conj A4 (conj A5 (conj A6 A7)))].
Qed.
Theorem far_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xv4_link.leanFront x) slot.
Proof.
 intros R0 R1. pose proof H as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & Ff & _). rewrite <-Ff.
 exact (lin3xz4_read.slot_leanF P f _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
Theorem far_read1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg (lin3xz1_miss.missF1 x) slot.
Proof.
 intros R0 R1. pose proof H as (R & (_ & D4 & _) & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big. pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & _ & Ff).
 intros q s Q Lm Ar. destruct (read_lean1F P f _ y G Fo Rs Big A B N3 N4 Gg mg sa sb q s D4 R0 R1 Rd Q Lm Ar) as (o & l & e & Run & M & D).
 exists o,l,e,(q+lin3xz1_read1.grow1 P sa sb). rewrite <-Ff. split;[exact Run|]. split;[exact M|]. assert (q<=q+lin3xz1_read1.grow1 P sa sb<=q+4*P+13) by (unfold lin3xz1_read1.grow1;destruct sa,sb;lia). split;[lia|]. split;[lia|exact D].
Qed.
Lemma far_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) half_le marks). Qed.
Theorem far_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[lin3r_rules.tm]->* dst /\ A (lin3xv4_visit.leanRow d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof H as (R0 & _ & _ & Rdy & _ & X12 & Q & _).
 exact (lin3xv4_visit.lean_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q band (fun _=>conj (proj1 (proj1 R0)) even_over) ltac:(lia) St Rt).
Qed.
Theorem far_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (lin3xz1_walk.edgeF (lin3xv4_link.leanFront x) (lin3xz1_miss.missF1 x) fr,3) lo hi (rowGrow d r x (S x)) 1 (lin3xv4_visit.leanRow d r x (S x)).
Proof.
 intros R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & _ & _ & _ & _ & X12 & _).
 exact (lin3xz1_walk.zero_walk d r x Big ltac:(lia) far_tags slot _ _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (far_read mg R0 R1)) (far_read1 mg R0 R1) R0 Lo Hi).
Qed.
Theorem far_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (lin3xv4_link.leanFront x,3) lo hi (rowGrow d r x (S (S x))) 1 (lin3xv4_visit.leanRow d r x (S (S x))).
Proof.
 intros Sp Dg Nf R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & Pl & _ & Rd & _ & X12 & _ & _ & _ & _ & _ & Cl). destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (lin3xz1_walk.raised_walk d r x Big ltac:(lia) far_tags Pl Rp Li Cl Dg slot _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (far_read mg R0 R1)) Sp Nf R0 Lo Hi).
Qed.
End Far.
