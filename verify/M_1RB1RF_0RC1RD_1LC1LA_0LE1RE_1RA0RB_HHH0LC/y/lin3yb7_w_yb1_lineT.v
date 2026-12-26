(* lin3yb7_w_yb1_lineT (stage lin3yb1), written by work/lin3yb1/gen_lineT.py from lin3yb7_w_yb1_lineR (Section Level, Join) and lin3yb7_w_yb1_lineF: THE LINE LEVEL FROM ROWS GIVEN AS FACTS, A CARRYING ROW MAY LIE UNDER A TIED ONE.
   rowsGood N   : the rows as lin3xy2_step.rowsGivenM asks them, plain and (for a root of edge3) with row two visited once more.   lin3yb7_w_yb1_lineR has row laws in this place; its text needs these two facts only.
   line_levelT  : stepAt k, or a stop with Own k, for ANY list Own with rowsGood N \/ Own (level N).   line_restsT : the same for the rung.
   offTN        : rowsGood off lin3yb7_w_yb1_lineR.gapListN RG (no date gap), LawF, FlagF, GoneF only: a tied row above a flagged one is always listed (lin3yb7_date.cut_above).
   offT         : rowsGood off gapList RG, for a row gap RG and a carry flag fl.  LawF, FlagF, GoneF as in lin3yb7_w_yb1_lineF;  TiedT : a flagged row under a tied row is in RG only if that tied row is dated below 32k+1609.
   A tied row above a carrying one pays: lin3xz5_up.tie_pays.   No level by itself, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_date lin3xy9_top.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
From L3 Require lin3yb7_w_yb1_ckind lin3yb1_grow3 lin3yb1_line2 lin3xx2_rest lin3xx2_cover lin3ya9_lcover lin3ya1_cond.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
From L3 Require lin3yb7_w_yb1_line3 lin3yb7_w_xy1_ckind.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation GAP_carry_tall := lin3yb7_w_yb1_line3.GAP_carry_tall.
From L3 Require lin3yb7_w_xy1_kind2 lin3e772_index lin3e259_index lin3yb1_edge1 lin3yb1_edge2 lin3yb7_w_xy1_line4 lin3e20_zone lin3e570_row lin3e41_fin lin3h22_values lin3xy2_step lin3xy2_low lin3yb7_w_xy2_kind lin3xw4_row lin3xv9_deep lin3xu2_core.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation rowsGivenM := lin3xy2_step.rowsGivenM.
From L3 Require lin3yb7_w_yb1_lineR lin3yb7_w_yb1_kindT lin3yb7_w_xz0_carry lin3xz5_up lin3e565_tail.
Import ListNotations.
From L3 Require lin3yb7_w_yb1_kindA lin3yb7_w_yb1_kind9 lin3yb7_w_yb1_ckind6 lin3yb1_stepM lin3yb7_w_yb1_edgeM lin3yb7_w_yb1_edge5 lin3yb7_w_yb1_grow5 lin3yb1_mlaw lin3yb7_w_xy5_cover.
Local Notation edge3 := lin3yb7_w_yb1_edge5.edge3.
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation endsAt := lin3yb7_w_yb1_lineR.endsAt.
Local Notation gapList := lin3yb7_w_yb1_lineR.gapList.
Definition rowsGood (N:nat) : Prop := (forall QE,lastTurnL (level N)<=QE<=6+lastTurnL (level N) -> rowsGivenM N (rootM (level N)) (rootS (level N)) QE (fun B B1=>B1=B) (fun _=>True)) /\ (forall QE,lastTurnL (level N)<=QE<=6+lastTurnL (level N) -> edge3 (level N) -> rowsGivenM N (rootM (level N)) (rootS (level N)) QE (lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S (rootM (level N))))) (fun f=>f=lin3f27_link.FE)).
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Ro : rowsGood N.
Let rowsR := proj1 Ro.
Let bumpedR := proj2 Ro.
(* ANY EXIT, ANY ROOT *)
Theorem behindT z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (rootS k) (S QE))) ->
 stepFrom N.
Proof.
 intros EN Z1 Kz Hq Zq Ex Nf Win. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _). pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Q2:S QE<=2*upn N). { assert (Pu:upn N=8*P0K k+16) by (unfold upperP,lin3e20_zone.Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) (lastTurnL k). clear. intros. lia. }
 assert (Lt:rootS k<=QE) by lia. assert (Bs:2*(8*k+64)<=rootS k) by lia.
 destruct (lin3yb7_w_yb1_edgeM.root_any N _ Kz K9 K41 QE Lt Zq) as [(ex & h & Br & f & Se & RL)|E3].
 - refine (lin3yb1_stepM.step_ofE ex N z (rootM k) (rootS k) QE (5+QE) h Br f fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq _ I Ex Nf (rowsR (5+QE) ltac:(lia)) _).
   + intros B B1 E. rewrite E. exact (RL B).
   + exact (lin3yb1_stepM.win_late N z (rootS k) h QE qe ex EN (proj1 (RL (fun X=>X))) Lt Q2 Se Win).
 - pose proof (bumpedR (5+QE) ltac:(lia) E3) as R. destruct E3 as (T3 & Np & L3).
   assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
   assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;lia).
   assert (Rt:lin3yb7_w_yb1_edge5.edgeR N (rootM k)) by exact (lin3yb7_w_yb1_edge5.edge_part N (rootM k) K7 ltac:(lia) ltac:(lia) L3).
   assert (RL:forall M M1,lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP k)) (lin3e570_row.rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S (rootM k))) M M1 ->
     lin3yb1_stepM.rootLawE (lin3yb1_mlaw.slack N) N (rootM k) (rootS k) (2*rootM k+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N (rootM k)] X) (lin3f27_link.FE,3) M M1).
   { intros M M1 V. rewrite Es. exact (lin3yb7_w_yb1_edgeM.edge_lawM N (rootM k) M M1 K7 (lin3yb1_own.own_depth N _ Kz K9) Rt (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) V). }
   assert (Rd:lin3ya7_exit.readyAt N (rootS k) (2*rootM k+8)).
   { pose proof (lin3yb1_edge1.edge_root_ready N (rootM k) K7 (proj1 Rt)) as Rd. rewrite <-Es in Rd. unfold lin3ya7_exit.readyAt.
     assert (Mk1:lin3e259_index.markerAt 2 (rootS k)=2*rootM k+8) by (rewrite Es;unfold lin3x03_mid.cutDate,lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);clear;lia). rewrite <-Mk1. exact Rd. }
   assert (Se:lin3yb1_mlaw.slack N<=3*upn N+10) by (unfold lin3yb1_mlaw.slack;clear;lia).
   exact (lin3yb1_stepM.step_ofE (lin3yb1_mlaw.slack N) N z (rootM k) (rootS k) QE (5+QE) _ _ _ fr qe _ _ EN Z1 K9 K41 Lf Bs Lt Zq RL eq_refl Ex Nf R (lin3yb1_stepM.win_late N z (rootS k) _ QE qe _ EN Rd Lt Q2 Se Win)).
Qed.
Theorem four_endsT : LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. assert (Lt:rootS k<Q) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) _). intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - refine (behindT z (S Q) _ _ EN Z1 Kz ltac:(lia) V (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) _). intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
 - destruct (lin3xx2_rest.lean_exit N K9 LS) as (Ex & _). refine (behindT z Q _ _ EN Z1 Kz ltac:(lia) Zq Ex ltac:(discriminate) _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Section Join.
Variable Own : nat->Prop.
Hypothesis Off : forall N,9<=level N -> level N mod 4=1 -> rowsGood N \/ Own (level N).
Lemma ends_atT k : 9<=k -> k mod 4=1 -> endsAt k -> stepFrom (k-4) \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E.
 destruct (Off (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41)) as [R|G];[left|right;rewrite E in G;exact (conj H G)].
 exact (four_endsT (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) R H).
Qed.
Theorem line_restsT k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>endsAt j /\ Own j) k.
Proof. intros K9 K41. pose proof (ends_atT k K9 K41) as F. unfold endsAt in F at 1. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
Theorem line_levelT k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k).
Proof.
 intros K9 K41. apply (lin3yb7_w_xy5_cover.stop_off _ k K9 K41 (line_restsT k K9 K41)).
 pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_restsT k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ (endsAt k /\ Own k)).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_atT k K9 K41 ltac:(unfold endsAt;tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
End Join.
(* THE ROWS FROM ROW LAWS *)
Theorem good_of N : 9<=level N -> level N mod 4=1 -> let k:=level N in let m:=rootM k in
 lin3yb1_date.topDatesL k m /\ lin3yb1_date.lU k m 0<m -> forall cy:nat->bool,
 (forall i,i+5<=k -> lin3yb1_date.lU k m i<lin3yb1_date.lM k m i -> lin3yb7_w_yb1_kindT.rowLawN N m (lin3yb7_w_yb1_kindA.belowA cy i) (cy i) i) ->
 (forall i,i+5<=k -> cy i=true -> lin3yb7_w_yb1_kindT.carryT N m i) -> (edge3 k -> lin3yb7_w_yb1_kindT.rowLawN N m true (cy 0) 0) -> rowsGood N.
Proof.
 intros K9 K41 k m (Tp & NT) cy Lw Cy L0. unfold m,k in *. clear m k. destruct (lin3yb7_date.cut_above (level N) (rootM (level N)) K9 Tp) as (c & CM & Mx & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (Lim:forall q,q<=4*rootM (level N)+11 -> @lin3h17_e546_gate.rootLimit true (level N) q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 split;intros QE Hq.
 - exact (lin3yb7_w_yb1_kindT.rows_ofT N (rootM (level N)) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia))).
 - intro E3. specialize (L0 E3). destruct E3 as (T3 & _ & L3).
   assert (X15:(rootX (level N)<=15*X (level N))%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level N))) ltac:(lia));unfold lin3e772_index.chargeAt in L3;lia).
   exact (lin3yb7_w_yb1_kindT.bumped_ofT N (rootM (level N)) c cy (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM Ti Lw Cy Mx
    (rootS (level N)) QE ltac:(lia) (lin3yb7_w_yb1_grow5.grow_own6 N _ (rootS (level N)) QE Kz K9 Tp Sr Hq) (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(lia)) L0
    (lin3yb7_w_xy1_kind2.four_two N (rootM (level N)) c (conj K9 (le_n _)) Lim Tp NT CM ltac:(lia) X15)).
Qed.
Lemma slot_four u : 9<=u -> lin3yb1_date.sl u=3 -> u mod 4=0.
Proof.
 unfold lin3yb1_date.sl. intros U9 H. pose proof (Nat.div_mod_eq (u-9) 4) as E. rewrite H in E. replace u with ((3+(u-9)/4)*4) by lia. apply Nat.Div0.mod_mul.
Qed.
Lemma third_big k u : 32*k+1609<=u -> 8*k+400<=lin3e565_tail.thirdLength u.
Proof. intro H. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (u-9) 4);lia. Qed.
Local Notation row_carry := lin3yb1_kind.row_carry.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Section Gaps.
Variable RG : nat->nat->nat->Prop.
Variable fl : nat->nat->nat->bool.
Hypothesis LawF : forall n m b i,9<=level n -> i+5<=level n -> ~RG (level n) m i -> (b=true -> ~lin3yb7_w_yb1_kind9.goneAt (level n) m i) -> lU (level n) m i<lM (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b (fl (level n) m i) i.
Hypothesis FlagF : forall k m i,fl k m i=true -> row_carry k m i.
Hypothesis TiedT : forall k m i,fl k m i=true -> lU k m (S i)=lM k m (S i) -> lU k m (S i)<32*k+1609 -> RG k m i.
Hypothesis GoneF : forall k m i,fl k m i=true -> lin3yb7_w_yb1_kind9.goneAt k m (S i) -> RG k m (S i).
Variable N : nat.
Local Notation k := (level N).
Theorem offTN : 9<=k -> k mod 4=1 -> ~lin3yb7_w_yb1_lineR.gapListN RG k -> rowsGood N.
Proof.
 intros K9 K41 NG. unfold lin3yb7_w_yb1_lineR.gapListN in NG. cbv zeta in NG. set (m:=rootM k) in *.
 assert (Tp:lin3yb1_date.topDatesL k m) by exact (lin3xy9_top.top_line k K9).
 assert (NT:lU k m 0<m) by (destruct (lt_dec (lU k m 0) m) as [H|H];[exact H|exfalso;apply NG;do 2 right;unfold GAP_two_tie;lia]).
 assert (Ro:forall i,i+5<=k -> ~RG k m i) by (intros i I G;apply NG;left;exists i;exact (conj I G)).
 destruct (lin3yb7_date.cut_index_free k m K9 Tp) as (c & CM & Ti).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 apply (good_of N K9 K41 (conj Tp NT) (fl k m)).
 - intros i I Lt. apply lin3yb7_w_yb1_kindT.law_front,LawF;[exact K9|exact I|exact (Ro i I)| |exact Lt]. destruct i as [|j];[discriminate|]. cbn [lin3yb7_w_yb1_kindA.belowA]. intros C G. exact (Ro (S j) I (GoneF _ _ _ C G)).
 - intros i I C. pose proof (FlagF _ _ _ C) as (Lt & Cap & Sl). fold m. pose proof (lin3yb1_date.low49 k m K9 Tp i I) as L49.
   assert (I6:S i+5<=k).
   { destruct (Nat.eq_dec i (k-5)) as [E|N0];[exfalso|lia]. pose proof Tp as (_ & _ & _ & _ & E5 & M5). rewrite E in Lt. lia. }
   unfold lin3yb7_w_yb1_kindT.carryT. cbv zeta. split;[exact I6|]. split;[exact Lt|].
   split;[exact (lin3yb7_w_xz0_carry.mark_row N m c (conj K9 (le_n _)) (lin3yb1_own.own_open N K9) Lim Tp NT CM i ltac:(lia) Sl Cap)|].
   intro E. exact (lin3xz5_up.tie_pays k m i ltac:(lia) L49 (slot_four (lU k m i) ltac:(lia) Sl) Lt E).
 - intro E3. apply lin3yb7_w_yb1_kindT.law_front,LawF;[exact K9|lia|exact (Ro 0 ltac:(lia))|intros _ G;apply NG;right;left;exact (conj E3 G)|exact (Nat.lt_lt_succ_r _ _ NT)].
Qed.
Theorem offT : 9<=k -> k mod 4=1 -> ~lin3yb7_w_yb1_lineR.gapList RG k -> rowsGood N.
Proof using LawF FlagF TiedT GoneF. intros K9 K41 NG. apply (offTN K9 K41). intro G. exact (NG (lin3yb7_w_yb1_lineR.listN_in RG k G)). Qed.
End Gaps.
