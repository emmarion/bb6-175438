(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e445_to_i49_final b2_to_s3_walk d0_to_e18_cycle e111_conv_to_int e122_to_i44_rear e126_to_e402_gate e134_to_i06_rear
 e17_to_e54_endl e221_to_e308_gate e237_to_xx0_contact e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e38_to_e239_charge e478_to_e478_gen
 e556_to_i44_tape e702_to_xd9_head e774_to_xu9_res e84_to_e734_frozen e724_to_xv5_poly f80_to_xv9_deep v07_to_xw2_touch w58_to_xw2_room
 e112_to_e216_room.
From L3 Require lin3e131_frzt1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation Lp := lin3k_phi.Lp.

Module lin3xe3_bottom.
(* six_at, six_as : the gap 6 Lp j as a number and as sixGap j. *)
Import lin3e126_read lin3e111_marg lin3e525_tick.
Local Notation LpN := lin3b1_jump.LpN.
Local Opaque BQ.
Lemma six_val j : Z.of_N (sixGap j)=(6*Z.of_N (LpN j))%Z.
Proof. unfold sixGap. lia. Qed.
Lemma six_at j : Z.of_N (N.of_nat (6*Lp j))=(6*Z.of_N (LpN j))%Z.
Proof. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Lemma six_as j : N.of_nat (6*Lp j)=sixGap j.
Proof. apply N2Z.inj. rewrite six_at,six_val. reflexivity. Qed.
End lin3xe3_bottom.

Module lin3exi_bottom.
(* The leading markers and the first train of a slot, from any front. *)
Import lin3e126_read lin3e20_zone lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep lin3f27_link
 lin3f23_read.
Local Opaque p4 BQ.
(* The reading of a unit S0 from the front fr: f is the front behind it, n the exact growth, r the last digit that the unit leaves. *)
Definition unitRead fr x r Rm P (S0:list lin3b2_rle.run->list lin3b2_rle.run) f n : Prop :=
 forall w s,Pnx P+P/8<=w -> w+Rm<=limit P -> standsAt x P fr w s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ frontAt x (Z.of_nat (Pnx P)) (p4 (Pnx P)) f (w+n) r e /\
  forall T,lin3b2_rle.den (S0 T) 0inf=o (lin3b2_rle.den T 0inf).
Lemma stands_up fr x P w s : 128<=P -> Pnx P+P/8<=w -> standsAt x P fr w s -> standsAt x (Pnx P) fr w s.
Proof. intros L W (b & B & H). exists b. split;[exact B|]. exact (next_size P (Pnx P) _ _ (lag fr x+w) _ _ ltac:(unfold Pnx;lia) ltac:(lia) H). Qed.
Theorem lead_read fr x P V gs K g :
 x<=1 -> 128<=P -> (forall y,y<=limit P -> (BQ y<=V)%Z) -> gs<>[] ->
 Forall (fun g=>(V<=Z.of_N g<=64*p4 (Pnx P))%Z) gs -> (forall d,endRes d gs=2) ->
 1<=K<=4*P -> (V<=Z.of_N g<=64*p4 (Pnx P))%Z ->
 unitRead fr x (rN g) (length gs+K+1) P (fun T=>trailRuns gs (runsA K (Some g) T)) (behindTrain fr) (length gs+K+2).
Proof.
 intros X L Co N Fit Last Kb G w s Q Lim H.
 destruct (block_unit fr x (Pnx P) (Pnx P) V w gs K g s X ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) N Fit Last
   (Co (lag (settled fr) x+w+(length gs+K)) ltac:(destruct fr;cbn [settled lag];lia)) G (fun _ _ _ A=>A) (stands_up fr x P w s L Q H)) as (e & E & A).
 do 2 eexists. exists e. split;[exact E|]. split;[rewrite Nat.add_assoc;exact A|]. intro T. rewrite lin3e718_object.view_unit. reflexivity.
Qed.
End lin3exi_bottom.

Module lin3xt2_read.
(* The gap after the last drop is followed by the six-gap marker
   at K. The size and final residue are independent of the price. *)
Import lin3e227_upper lin3e525_tick.
Local Notation endRes := lin3e714_step.endRes.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis KP : 1<=K<P.
Local Notation t := (Z.to_N (3*(tollL P-x)+14)).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma tail_shape : length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 unfold tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;(6*lin3b1_jump.LpN K)%N]=_). rewrite lin3e714_step.endRes_snoc. exact (lin3e111_int.six_res K).
Qed.
(* The markers that a descent leaves lie above any w that the lowest of them
   and the rest of the fee pay. *)
Lemma tail_fit w X : (w<=6*Z.of_N (lin3b1_jump.LpN K))%Z -> (w<=3*(tollL P-x)+12<=64*X)%Z -> (lin3e93_sweep.p4 P<=X)%Z ->
 Forall (fun g=>(w<=Z.of_N g<=64*X)%Z) (sixGap P::tailGs).
Proof.
 intros Kp Tp Px. pose proof (lin3e35_hcr.pow4_L P) as Six. rewrite <-lin3e93_sweep.p4_eq,lin3e93_sweep.fourS in Six.
 assert (Any:forall j,K<=j<=P -> (w<=Z.of_N (sixGap j)<=64*X)%Z).
 { intros j Jb. pose proof (lin3xw8_pick.lp_mono K j (proj1 Jb)). pose proof (lin3xw8_pick.lp_mono j P (proj2 Jb)).
   rewrite lin3xe3_bottom.six_val. lia. }
 constructor;[apply Any;lia|]. unfold tailGs,lin3e108_l1.leanGs. apply Forall_app. split.
 - rewrite Forall_map. apply Forall_rev,Forall_forall. intros i I. apply in_seq in I. apply (Any (K+i));lia.
 - constructor;[lia|]. constructor;[apply (Any K);lia|constructor].
Qed.
End Read.
Definition wordAt (P r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
End lin3xt2_read.

Module lin3xx3_fit.
(* The reading of the ladder's tape with the floor 4^f, f any index with thinF P <= 4^f (lin3xw8b_num.cost_F: the cost of the longest row). *)
(* the floor f: every register size the walk meets costs at most 4^f *)
Import lin3v07_zero lin3f27_link lin3e105_skel lin3e714_train lin3i03_meter lin3e20_zone lin3e111_marg lin3b1_jump lin3e51_wakef lin3e93_sweep
 lin3e131_frzt1 lin3v04_frozen.
Local Opaque p4 BQ.
Definition floorOK P f : Prop := N.to_nat 512<=P /\ 6<=f /\ f<=P/2 /\ (lin3xw8b_num.thinF P<=p4 f)%Z.
Definition fitF P f (g:N) : Prop := (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma floor_le P f : floorOK P f -> (p4 f<=p4 P)%Z.
Proof. intros (A & _ & B & _). apply lin3e216_room.compare_p4. pose proof (Nat.Div0.div_le_upper_bound P 2 P ltac:(lia)). lia. Qed.
Lemma cost_f P f q : floorOK P f -> q<=limit P -> (BQ q<=p4 f)%Z.
Proof. intros (_ & _ & _ & F) Q. pose proof (lin3xw8b_num.cost_F P q Q). lia. Qed.
Lemma floor_size P f : floorOK P f -> (4096<=p4 f /\ 1024*p4 f<=p4 P)%Z.
Proof.
 intros (Big & F & H & _). pose proof (Nat.div_mod_eq P 2).
 split;[exact (lin3e216_room.compare_p4 6 f ltac:(lia))|].
 pose proof (lin3e216_room.compare_p4 (5+f) P ltac:(lia)) as M.
 rewrite !p4_eq in M|-*. rewrite Nat2Z.inj_add,Z.pow_add_r in M by lia. exact M.
Qed.
(* Markers alone take one cell each. The last of them sets the residue. *)
Lemma marks_unit fr x P V gs r : x<=1 -> 128<=P -> (forall y,y<=limit P -> (BQ y<=V)%Z) -> gs<>[] ->
 Forall (fun g=>(V<=Z.of_N g<=64*p4 (Pnx P))%Z) gs -> (forall d,lin3e714_step.endRes d gs=r) ->
 lin3exi_bottom.unitRead fr x r (length gs+1) P (trailRuns gs) (settled fr) (length gs).
Proof.
 intros X L Co N Fit Last w s Q U H.
 destruct (block_read fr (Z.of_nat (Pnx P)) x (p4 (Pnx P)) V w gs s X ltac:(unfold Pnx;lia) (big_price (Pnx P) ltac:(unfold Pnx;lia)) N Fit
   (Co (lag (settled fr) x+w+length gs) ltac:(destruct fr;cbn [settled lag];lia)) (lin3exi_bottom.stands_up fr x P w s L Q H)) as (b & e & V1 & M). rewrite Last in M.
 do 2 eexists. exists e. split;[exact V1|]. split;[exact M|]. intro T. rewrite trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
(* A direct fit differs between the fronts only in the top level used to
   compute the available space, and FE takes one cell more. *)
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation room_side := lin3xw8b_num.room_side.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Lemma direct_word (b:bool) x mg P f p g r w s :
  x<=1 -> (1<=mg)%Z -> floorOK P f -> f<=p -> p+1<=Pnx P -> room_side b P p g r ->
  w+p+2<=limit P -> frontAt x mg (p4 (Pnx P)) (if b then F1 else FE) w 0 s ->
  exists a, StepM s (fun t=>fzB p ([S0]^^(N.to_nat g) *> t)) (lin3e51_wakef.fzcl p+N.to_nat g+6) a /\
    frontAt x mg (p4 (Pnx P)) F1 (w+p+if b then 2 else 3) r a.
Proof.
  intros X R Fo Pf Pp (Gb & Gr & Gp) U H. set (q:=lag (if b then F1 else FE) x+w). assert (Q:q=if b then w else 1-x+w) by (unfold q;destruct b;reflexivity).
  pose proof Fo as (L & F0 & _). pose proof (proj1 (floor_size P f Fo)).
  assert (L1:128<=Pnx P) by (unfold Pnx;lia).
  assert (Six:(BQ q<=Z.of_N (6*LpN (topB b p)) /\ Z.of_N (6*LpN (topB b p))+40<=32*p4 (Pnx P))%Z).
  { assert (Z0:f<=S (topB b p)<=Pnx P) by (unfold topB;destruct b;lia).
    pose proof (lin3e35_hcr.pow4_L (topB b p)) as E. rewrite <-p4_eq in E.
    pose proof (lin3e216_room.compare_p4 _ _ (proj1 Z0)).
    pose proof (lin3e216_room.compare_p4 _ _ (proj2 Z0)).
    pose proof (cost_f P f q Fo ltac:(destruct b;lia)). lia. }
  pose proof (lin3xw8b_num.cost_F P (w+p+if b then 0 else 1) ltac:(destruct b;lia)) as B.
  set (t:=if b then FromEven else FromE).
  assert (Cg:lin3e51_wakef.charge p (train_size t p) (needB b p) g)
    by (destruct b;[exact (lin3xw2_room.short_charge p g ltac:(lia) Gb)|exact (bnE_charge p g ltac:(lia) Gb)]).
  destruct (read_frozen mg mg (Pnx P) (p4 (Pnx P)) t (if b then 1-x else x) q 0 p s g (needB b p)) as (a & E & M);
    [exact R|exact R|exact L1|exact (big_price _ L1)|unfold t;destruct b;cbn [train_size];lia|destruct b;exact (proj1 Six)
    |destruct b;exact (proj2 Six)|destruct b;exact (N2Z.is_nonneg _)|exact Cg| |clear;unfold bokP;destruct b;cbn [t accepts];lia|exact (fun _ _ _ F=>F)|destruct b;exact H|].
  - replace (nextQ t (if b then 1-x else x) q+train_size t p) with (w+p+if b then 0 else 1) by (unfold t;clear - X Q Pf F0;destruct b;cbn [nextQ train_size];lia). lia.
  - exists a. split;[exact E|]. rewrite Gr in M.
    replace (leaveQ t (if b then 1-x else x) q p) with (w+p+if b then 2 else 3) in M by (unfold t,leaveQ;clear - X Q Pf F0;destruct b;cbn [nextQ train_size];lia). destruct b;exact M.
Qed.

(* The sum of the two charges increases with the label. A single
   payment for the longest word therefore covers both readers on every rung. *)
Import lin3e775_walk lin3xu9_price.
Local Open Scope Z_scope.
Lemma paid_side b P f q n T g r : let p:=(q+n+2)%nat in
 floorOK P f -> (p<=2*P+2)%nat -> T<=0 ->
 Z.of_N g<=64*p4 (Pnx P) -> lin3xu3_num.pays P n T g r ->
 room_side b P p (Z.to_N (Z.of_N g-4-shortCost q n T)) r.
Proof.
 intros p Fo Top N U (M & A).
 pose proof (lin3xw8_pick.lp_mono (topB b p) (2*P+2) ltac:(unfold topB;destruct b;lia)).
 destruct (paid_gap b q n T (Z.of_N g) (p4 P) _ N (lin3f27_link.p4_nonneg P) ltac:(fold p;lia) U)
   as (_ & L & Range & R). fold p in L,Range,R.
 pose proof (floor_le _ _ Fo). destruct Fo as (_ & _ & _ & Thin).
 split;[exact L|]. split;[apply Nat2Z.inj;rewrite R;exact M|lia].
Qed.
End lin3xx3_fit.
