(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e111_conv_to_int
 e122_to_i44_rear e126_to_e402_gate e131_to_f79_base e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf
 e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e478_to_e478_gen e556_to_i44_tape e724_to_xv5_poly e726_to_xu2_inst e741_to_v07_marg
 e702_to_xd9_head e774_to_xu9_res e77_to_e98_inst e84_to_e734_frozen e93_to_e191_boundary f10_to_f10_stage f80_to_xv9_deep v07_to_xw2_touch w58_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation Lp := lin3k_phi.Lp.

Module lin3xe3_bottom.
(* mark_any : one marker read on KE or K1 by a register with the reserve X (margin r X), size one more.
   six_at, six_as : the gap 6 Lp j as a number and as sixGap j. *)
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e714_reserve lin3e714_step lin3e93_sweep.
Local Notation LpN := lin3b1_jump.LpN.
Local Opaque BQ.
Lemma mark_any r X k h q b s g :
 k<>KV -> (1<=r)%Z -> margin r X k h q b s -> (64<=X)%Z -> 64<=q ->
 (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros K R M B Q L U. refine (marker_any r X k h q b s g R B Q K M _ U).
 pose proof (BQ_ge q). unfold mkGc. destruct k,b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma six_val j : Z.of_N (sixGap j)=(6*Z.of_N (LpN j))%Z.
Proof. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq. lia. Qed.
Lemma six_at j : Z.of_N (N.of_nat (6*Lp j))=(6*Z.of_N (LpN j))%Z.
Proof. rewrite lin3b1_jump.LpN_eq. lia. Qed.
Lemma six_as j : N.of_nat (6*Lp j)=sixGap j.
Proof. apply N2Z.inj. rewrite six_at,six_val. reflexivity. Qed.
End lin3xe3_bottom.

Module lin3exi_bottom.
(* The leading markers and the first train. The reader may
   arrive from KE, KV or K1. *)
Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e714_reserve lin3e714_step
 lin3e714_train lin3e93_sweep lin3f10_guard lin3f23_read.
Local Opaque p4 BQ.
Fixpoint endRes (b:nat) (gs:list N) : nat := match gs with [] => b | g::t => endRes (rN g) t end.
Lemma endRes_snoc gs g : forall b,endRes b (gs++[g])=rN g.
Proof. induction gs as [|a gs IH];intro b;[reflexivity|]. exact (IH _). Qed.
Lemma marks r X k h V gs : k<>KV -> (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<length gs -> (BQ (q+j)<=V)%Z) -> margin r X k h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X k h (q+length gs) (endRes b gs) d.
Proof.
 intros K R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(cbn [length];lia)) as C0. rewrite Nat.add_0_r in C0.
   destruct (lin3xe3_bottom.mark_any r X k h q b s g K R M Y Q ltac:(lia) ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia)) as (e & E1 & D1).
   + intros j J. replace (S q+j) with (q+S j) by lia. apply Co. cbn [length]. lia.
   + exact D.
   + exists e. cbn [vtrain length endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
(* The first marker g of a rear, from KE at size q or from KV at size q+1: the register goes on with g's residue at size q+1. *)
Lemma mark_first x mg P w g q s : lin3f10_guard.rOK mg -> 128<=P -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> (BQ q<=w)%Z -> (BQ (S q)<=w)%Z -> (w<=p4 P)%Z -> (w<=Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xu3_core.frontX x mg P q s ->
 exists a,vmk s g=Some a /\ margin (mg+1) (p4 (Pnx P)) KE x (S q) (rN g) a.
Proof.
 intros R0 L Q C0 C1 Wp [G1 G2] H. assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R0;lia). assert (EC:Pnx P=4*P+8) by reflexivity.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia). pose proof (lin3e714_train.big_price (Pnx P) ltac:(lia)) as X1.
 pose proof (fun j n b0=>lin3f23_read.lift_any mg (p4 P) (Pnx P) j x n b0 s R0 ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia)) as Up. destruct H as [H|H].
 - exact (lin3xe3_bottom.mark_any (mg+1) (p4 (Pnx P)) KE x q 3 s g ltac:(discriminate) R (Up KE q 3 ltac:(lia) H) X1 ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (lin3e714_step.rejoin_any (mg+1) (p4 (Pnx P)) x (S q) s g R X1 ltac:(lia) ltac:(lia) (Up KV (S q) 3 ltac:(lia) H) ltac:(lia) ltac:(lia)).
Qed.
(* KV rejoins KE at the first marker. F1 stays on K1. Every subsequent
   marker takes one pair on either path, leaving its own residue. *)
Definition entryB (b:bool) x mg P q s :=
 if b then lin3xu3_core.at0 x mg P lin3f27_link.F1 q s else lin3xu3_core.frontX x mg P q s.
Definition markKind (b:bool) := if b then K1 else KE.
Definition markDigit (b:bool) x := if b then 1-x else x.
Lemma mark_kind_ok b : markKind b<>KV.
Proof. destruct b;discriminate. Qed.
Lemma read_marks b x mg P w g gs q s :
 rOK mg -> 128<=P -> (w<=p4 P)%Z -> (forall y,y<=limit P -> (BQ y<=w)%Z) ->
 Forall (fun h=>(w<=Z.of_N h<=64*p4 (Pnx P))%Z) (g::gs) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> S q<=limit P -> q+length gs<=limit P -> entryB b x mg P q s ->
 exists e,vtrain s (g::gs)=Some e /\
  margin (mg+1) (p4 (Pnx P)) (markKind b) (markDigit b x) (S q+length gs) (endRes (rN g) gs) e.
Proof.
 intros O L Wp Cost Fit Q Q1 U H. inversion_clear Fit as [|? ? G F].
 assert (R:(1<=mg+1)%Z) by (unfold rOK in O;lia).
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as B.
 pose proof (Cost q ltac:(lia)) as C. assert (Q0:64<=q) by (unfold Pnx in Q;lia).
 assert (Start:exists a,vmk s g=Some a /\
   margin (mg+1) (p4 (Pnx P)) (markKind b) (markDigit b x) (S q) (rN g) a).
 { destruct b.
   - pose proof (lift_any mg (p4 P) (Pnx P) K1 (1-x) q 3 s O
       ltac:(rewrite p4_eq;apply Z.pow_nonneg;lia) ltac:(lia) H) as M.
     exact (lin3xe3_bottom.mark_any _ _ K1 _ _ _ _ g ltac:(discriminate) R M B Q0 ltac:(lia) ltac:(lia)).
   - exact (mark_first x mg P w g q s O L Q C (Cost (S q) ltac:(lia)) Wp G H). }
 destruct Start as (a & V & M).
 destruct (marks (mg+1) (p4 (Pnx P)) _ (markDigit b x) w gs (mark_kind_ok b) R B ltac:(lia) F (S q) _ a
   ltac:(lia) ltac:(intros j J;apply Cost;lia) M) as (e & E & A).
 exists e. split;[cbn [vtrain];rewrite V;exact E|exact A].
Qed.
(* A block of markers ending in residue two, one train and its payment.
   Only the final bank operation depends on which front entered. *)
Definition exitK (b:bool) := if b then KE else KV.
Definition offset (b:bool) x := if b then x else 0.
Theorem lead_read b x mg P w g0 gs K r0 q s :
 x<=1 -> rOK mg -> 128<=P -> (w<=p4 P)%Z -> (forall y,y<=limit P -> (BQ y<=w)%Z) ->
 Forall (fun g=>(w<=Z.of_N g<=64*p4 (Pnx P))%Z) (g0::gs) -> (forall d,endRes d (g0::gs)=2) ->
 1<=K<=4*P -> (w<=Z.of_N r0<=64*p4 (Pnx P))%Z ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+(length (g0::gs)+K+3)<=limit P ->
 entryB b x mg P q s ->
 exists e,vobj s (OA ((g0::gs)++dtsN K) r0)=Some e /\
  margin (mg+1) (p4 (Pnx P)) (exitK b) x (q+(length (g0::gs)+K+3-offset b x)) (rN r0) e.
Proof.
 intros X O L Wp Co Fit Last Kb Rf Q Lim H. cbn [length] in Lim |- *.
 destruct (read_marks b x mg P w g0 gs q s O L Wp Co Fit Q ltac:(lia) ltac:(lia) H) as (a & V & M).
 pose proof (Last 0) as Lr. cbn [endRes] in Lr. rewrite Lr in M.
 set (C:=Pnx P) in *. assert (EC:C=4*P+8) by reflexivity.
 assert (R:(1<=mg+1)%Z) by (unfold rOK in O;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 pose proof (big_price C ltac:(lia)) as X1. assert (LC:limit P<=limit C) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 destruct (scale_six (mg+1) C (markKind b) (markDigit b x) K R ltac:(lia) (mark_kind_ok b) ltac:(lia)
     (S q+length gs) a ltac:(lia) ltac:(lia) M) as (u & E & T).
 set (d:=S q+length gs+K) in *. pose proof (Co d ltac:(unfold d;lia)) as Cd.
 destruct (bank_end (mg+1) (p4 C) (markKind b) (markDigit b x) d u r0 (exitK b) x (3+d-offset b x)
     R ltac:(lia) X1 ltac:(unfold d;lia) (mark_kind_ok b) T ltac:(lia) ltac:(lia)
     ltac:(destruct b,x as [|[|x']];try reflexivity;try (rewrite Nat.sub_0_r;reflexivity);exfalso;lia))
   as (e & End & M0).
 exists e. split.
 - unfold vobj. rewrite vtrain_app,V,E. exact End.
 - replace (q+(S (length gs)+K+3-offset b x)) with (3+d-offset b x)
     by (unfold d,offset;destruct b;lia). exact M0.
Qed.
End lin3exi_bottom.

Module lin3xt2_read.
(* The gap after the last drop is followed by the six-gap marker
   at K. The size and final residue are independent of the price. *)
Import lin3e105_skel lin3e227_upper lin3e525_tick.
Local Notation endRes := lin3exi_bottom.endRes.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis KP : 1<=K<P.
Local Notation t := (Z.to_N (3*(tollL P-x)+14)).
Definition tailGs : list N := lin3e108_l1.leanGs K (P-K-1) t.
Lemma tail_shape : length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof.
 unfold tailGs,lin3e108_l1.leanGs. split.
 - rewrite length_app,length_map,length_rev. unfold lin3e24_law.frB. rewrite length_map,length_seq. cbn [length]. lia.
 - intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;N.of_nat (6*Lp K)]=_). rewrite lin3exi_bottom.endRes_snoc,lin3xe3_bottom.six_as. exact (lin3e111_int.six_res K).
Qed.
End Read.
Definition wordAt (P r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ lin3e723_intro.priceB P sv /\ lin3e39_sz.ChSz P /\ lin3e723_intro.residueB P sv=3 end.
End lin3xt2_read.

Module lin3xx3_fit.
(* The reading of the ladder's tape with the floor 4^f, f any index with thinF P <= 4^f (lin3xw8b_num.cost_F: the cost of a register is polynomial in P). *)
(* the floor f: every register size the walk meets costs at most 4^f *)
Import lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read lin3e714_step
 lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3b1_jump lin3e51_wakef lin3e123_tg lin3e93_sweep
 lin3xu3_core.
Local Opaque p4 BQ.
Definition floorOK P f : Prop := 512<=P /\ 128<=f /\ f<=P/2 /\ (lin3xw8b_num.thinF P<=p4 f)%Z.
Definition fitF P f (g:N) : Prop := (p4 f<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma floor_le P f : floorOK P f -> (p4 f<=p4 P)%Z.
Proof. intros (A & _ & B & _). apply lin3x11_debris.p4_mono. pose proof (Nat.Div0.div_le_upper_bound P 2 P ltac:(lia)). lia. Qed.
Lemma cost_f P f q : floorOK P f -> q<=limit P -> (BQ q<=p4 f)%Z.
Proof. intros (_ & _ & _ & F) Q. pose proof (lin3xw8b_num.cost_F P q Q). lia. Qed.
Lemma floor_size P f : floorOK P f -> (4096<=p4 f /\ 1024*p4 f<=p4 P)%Z.
Proof.
 intros (Big & F & H & _). pose proof (Nat.div_mod_eq P 2).
 split;[exact (lin3x11_debris.p4_mono 6 f ltac:(lia))|].
 pose proof (lin3x11_debris.p4_mono (5+f) P ltac:(lia)) as M.
 rewrite !p4_eq in M|-*. rewrite Nat2Z.inj_add,Z.pow_add_r in M by lia. exact M.
Qed.
Definition entryB := lin3exi_bottom.entryB.
Lemma marks_prefix (b:bool) x mg P f m0 ms G q s :
  floorOK P f -> rOK mg -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
  Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> S q+length ms<=limit P -> entryB b x mg P q s ->
  exists o l a, StepM s o l a /\
    margin (mg+1) (p4 (Pnx P)) (if b then K1 else KE) (if b then 1-x else x) (S (S q+length ms)) 0 a /\
    forall T, den (trailRuns ((m0::ms)++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros Fo R All Fit E Q U H.
 assert (F:Forall (fitF P f) (m0::ms++[G])).
 { inversion_clear All. constructor;[assumption|apply Forall_app;split;auto]. }
 destruct (lin3exi_bottom.read_marks b x mg P (p4 f) m0 (ms++[G]) q s
    R ltac:(pose proof (proj1 Fo);lia) (floor_le _ _ Fo) (fun y=>cost_f _ _ y Fo)
    F Q ltac:(lia) ltac:(rewrite length_app;cbn [length];lia) H) as (a & V & M).
 rewrite lin3exi_bottom.endRes_snoc,E,length_app in M. cbn [length] in M.
 rewrite Nat.add_1_r,Nat.add_succ_r in M.
 do 2 eexists. exists a. split;[exact (lin3f79_base.vtrainC_okL _ _ _ V)|].
 split;[exact M|]. intro T. rewrite trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
Lemma half_floor P : 512<=P -> floorOK P (P/2).
Proof. intro L. split;[exact L|]. split;[pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia|]. split;[lia|]. pose proof (lin3xw8b_num.F_half P L). pose proof (p4_nonneg (P/2)). lia. Qed.
(* A single gap preserves the incoming side and sets the residue. *)
Lemma gap_step side x mg P G r y s :
 rOK mg -> 128<=P -> rN G=r -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+1<=limit P -> entryB side x mg P y s ->
 exists o l e,StepM s o l e /\
 margin (mg+1) (p4 (Pnx P)) (lin3exi_bottom.markKind side) (lin3exi_bottom.markDigit side x) (y+1) r e /\
 forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R L <- B Y U H.
 destruct (lin3exi_bottom.read_marks side x mg P (p4 P) G [] y s R L (Z.le_refl _)
   (fun j=>lin3e707_cost.small_cost P j L) (Forall_cons _ B (Forall_nil _))
   Y ltac:(lia) ltac:(cbn [length];lia) H) as (e & V & M).
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ V)|].
 cbn [length] in M. rewrite Nat.add_0_r in M. split;[rewrite Nat.add_1_r;exact M|].
 intro T. rewrite trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
(* A direct fit differs between sides only in the top level used to
   compute the available space. The exit on both sides is K1, head 1-x. *)
Local Notation topB := lin3xw2_room.topB.
Local Notation needB := lin3xw2_room.needB.
Local Notation room_side := lin3xw8b_num.room_side.
Lemma direct_word (b:bool) x mg P f p g r q s :
  let d:=(if b then 0 else x) in
  d<=1 -> rOK mg -> floorOK P f -> f<=p -> p+1<=Pnx P -> room_side b P p g r ->
  66<=q -> q+p+1<=limit P ->
  margin mg (p4 (Pnx P)) (if b then K1 else KE) (if b then 1-x else x) q 0 s ->
  exists a, StepM s (fun t=>fzB p ([S0]^^(N.to_nat g) *> t)) (length (fzBL p (N.to_nat g))) a /\
    margin mg (p4 (Pnx P)) K1 (1-x) (q+p+2+d) r a.
Proof.
  intros d D R Fo Pf Pp (Gb & Gr & Gp) Q U H.
  pose proof Fo as (L & F0 & _). pose proof (big_price f F0).
  assert (L1:128<=Pnx P) by (unfold Pnx;lia).
  assert (Six:(BQ q<=Z.of_N (6*LpN (topB b p)) /\ Z.of_N (6*LpN (topB b p))+40<=32*p4 (Pnx P))%Z).
  { assert (Z0:f<=S (topB b p)<=Pnx P) by (unfold topB;destruct b;lia).
    pose proof (lin3e35_hcr.pow4_L (topB b p)) as E. rewrite <-p4_eq in E.
    pose proof (lin3x11_debris.p4_mono _ _ (proj1 Z0)).
    pose proof (lin3x11_debris.p4_mono _ _ (proj2 Z0)).
    pose proof (cost_f P f q Fo ltac:(lia)). lia. }
  pose proof (lin3xw8b_num.cost_F P (q+p+d) ltac:(lia)) as B.
  destruct b; cbn [topB needB] in Six,Gb,Gr,Gp; cbn in d; unfold d in B.
  - rewrite Nat.add_0_r in B. assert (Cg:lin3e126_foldz.bchkG p g=true).
    { apply lin3xw2_room.short_check;lia. }
    pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)).
    destruct (lin3v07_marg.short_word mg (Pnx P) p (1-x) q 0 s g R L1 ltac:(lia)
      Q ltac:(lia) (proj1 Six) (proj2 Six) Cg ltac:(lia) (or_introl eq_refl) H) as (a & E & M).
    exists a. rewrite Gr in M. unfold d. rewrite Nat.add_0_r. split;[exact E|exact M].
  - destruct (frozen_margin mg (Pnx P) x q 0 s p g (proj1 R) L1 ltac:(lia) ltac:(lia)
      (proj1 Six) (proj2 Six) Gb ltac:(replace (q+x+p) with (q+p+x) by lia;lia) H) as (a & E & M).
    exists a. rewrite Gr in M. replace (q+p+2+d) with (q+x+p+2) by lia.
    split;[exact E|exact M].
Qed.

Theorem read_dropsB (b:bool) x mg P f m0 ms p G g r q s :
  (if b then 0 else x)<=1 -> floorOK P f -> rOK mg -> rOK (mg+1) ->
  Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
  f<=p -> p+length (m0::ms)=2*P+3 -> room_side b P p g r ->
  Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+2*P+13<=limit P -> entryB b x mg P q s ->
  exists o l e, StepM s o l e /\
    margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+(if b then 0 else x)) r e /\
    forall T, den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g)::T)) 0inf=o (den T 0inf).
Proof.
  intros D Fo R0 R1 All Hg G0 Ph Sum Rm Q Lim H. cbn [length] in Sum.
  destruct (marks_prefix b x mg P f m0 ms G q s Fo R0 All Hg G0 Q ltac:(lia) H)
    as (o & l & u & S1 & M & A).
  pose proof Fo as (L & F & _). unfold Pnx in Q.
  destruct (direct_word b x (mg+1) P f p g r (S (S q+length ms)) u D R1 Fo Ph
    ltac:(unfold Pnx;lia) Rm ltac:(lia) ltac:(lia) M) as (a & S2 & Ma).
  do 2 eexists. exists a. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split.
  - replace (q+2*P+6) with (S (S q+length ms)+p+2) by lia. exact Ma.
  - intro T. rewrite A,sRuns_den,WOv_fzB by lia. reflexivity.
Qed.

(* The sum of the two charges increases with the label. A single
   payment for the longest word therefore covers both readers on every rung. *)
Import lin3e775_bill lin3e775_walk lin3xu9_price.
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
Local Close Scope Z_scope.
(* The j+1 labels and the remaining word together occupy 2P+3 places.
   The starting front determines the single possible extra step. *)
Theorem tape_read (b:bool) x mg P f j ws q n T g r y s :
 (if b then 0 else x)<=1 -> floorOK P f -> j+f<=P -> length ws=S j ->
 1<=n<=P -> q=P-j+(P-n) -> Forall (fitF P f) (List.map (fun m=>Z.to_N (m-2)) ws) ->
 fitF P f (Z.to_N (shortToken n T-2)) -> rN (Z.to_N (shortToken n T-2))=0 ->
 (T<=0)%Z -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xu3_num.pays P n T g r ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+2*P+13<=limit P -> entryB b x mg P y s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (y+2*P+6+(if b then 0 else x)) r e /\
  forall R,den (trailRuns (lin3xu2_row.dropped ws (shortToken n T)) (lin3xu2_row.shortTape g R q n T)) 0inf=o (den R 0inf).
Proof.
 intros X01 Fo Jf Len N Q All Tk T0 Neg Up Rm R0 R1 Y Lim Fr.
 unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. destruct ws as [|w ws];[discriminate|]. cbn [List.map length] in *.
 replace (q+n+3) with (S (q+n+2)) by lia.
 refine (read_dropsB b x mg P f _ _ (q+n+2) _ _ r y s X01 Fo R0 R1 All Tk T0
           ltac:(lia) ltac:(cbn [length];rewrite length_map;lia) _ Y Lim Fr).
 exact (paid_side b P f q n T g r Fo ltac:(lia) Neg Up Rm).
Qed.
End lin3xx3_fit.
