(* lin3xy0_row, by hand (stage lin3xy0): ROW j OF LEVEL k WITH ITS DEADLINE RAISED BY ONE, marker 0 saved or gone at the added date (lin3xu0_state.raisedOK).
   rw_tall     : a paid row; lin3ya6_lcover.rw_paid without its hypothesis ~gone_tall.
   rw_lean_any : a leaning row; lin3ya6_lcover.rw_lean without its hypothesis that marker 0 is saved.
   Any row j; entry fronts FE and F1.  No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya2_lean.
From L3 Require lin3xy0_link lin3ya6_lcover lin3ya8_z_xv4_link lin3ya8_z_xt0_tall lin3xt0_tall lin3xu0_row lin3exv_edge lin3xf5_mark lin3e716_turn lin3e663_drift lin3e695_edge lin3e695_turn lin3i43_lean lin3i17_zone lin3xi2_gone lin3h97_row lin3e716_iter lin3e93_sweep lin3w12_rowg lin3h78_wide lin3w11_rows lin3v13_scan lin3i12_fee lin3e40_w4.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Lemma two_before : 5<=m -> lin3exv_edge.spentMark d r m -> 1<wideMarker d r (m-1).
Proof.
 intros M5 (_ & _ & A0 & A1). destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au).
 apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (m-1) 2 2);lia|lia|lia].
Qed.
Lemma digits_at : x<m -> (AP P<rowPrice d r x)%Z -> lin3e716_turn.digitOK d r m.
Proof.
 intros Lt A. destruct (lin3xu0_row.row_ready k j K J Lt) as (V & Li & _ & _ & _ & Mk).
 destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) A) as (Fo & _).
 exact (lin3e716_turn.digits_from d r (S j) x V Li Mk Fo m ltac:(lia)).
Qed.
Lemma toll_ap : (AP P<tollL P)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af.
 pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as S0. lia.
Qed.
Lemma toll_pos : (0<=tollL P)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as S0. lia.
Qed.
Theorem rw_tall f : GoodE k j -> kindE k j=Reg Paid -> raisedOK k j -> f<>FV -> RW k j true f.
Proof.
 intros G E Rs Nf. destruct Rs as [Sv|Sp].
 { apply (rw_paid k j f K J G E (or_introl Sv));[intros (N & _);lia|exact Nf]. }
 destruct (good_reg k j _ G E) as (Pk & (U13 & F & Z0)). rewrite <-Pk in F. destruct F as (Lt & Tl).
 pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 pose proof (lin3xu0_row.row_basic k j K J) as B. pose proof (lin3xu0_row.row_lam k j K J) as El. pose proof (lin3xu0_row.row_lined k j K J) as Lu.
 destruct (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 pose proof (proj1 (proj1 Rg)) as Big. pose proof toll_ap as Ta.
 pose proof (lin3i17_zone.cut_gaps d r x m _ B ltac:(lia)) as Pf0. pose proof (lin3xu0_row.row_marked k j K J Lt) as Mk0.
 pose proof (lin3ya8_z_xt0_tall.tall_layers d r (S j) x m Pl El Rp Lu Mk0 Tl Pf0 ltac:(lia) Lt Z0) as Gd.
 pose proof (lin3ya8_z_xt0_tall.last_tall d r x m Pl ltac:(lia) Lt) as La. pose proof (lin3ya8_z_xt0_tall.saved_tall d r x m ltac:(lia) Lt) as St.
 assert (T1:1<wideMarker d r (m-1)) by (apply two_before;[clear -U13 Lt;lia|exact Sp]).
 assert (Et:exists a,m-x=S a) by (exists (m-x-1);lia). destruct Et as (a & Et). rewrite Et in Gd,La,St.
 destruct (slot_here k j ltac:(lia)) as (Sl & Es).
 destruct (lin3w12_rowg.slot_any d r _ _ x Rg (proj1 (proj2 Pl)) ltac:(rewrite El;apply lin3e40_w4.lamT_ge) Sl Es (fun a0 A=>lin3i12_fee.basic_early _ _ _ _ _ a0 B A)) as (Bk & Bf).
 destruct (rok j) as (R0 & R1). intros lo hi Lo Hi. rewrite E in Hi|-*. cbn [erowG erowB enextS nextS] in Hi|-*.
 unfold rowV,lim in Hi|-*. cbv zeta in Hi|-*. cbn [lin3f27_fold.rowsRuns lin3f27_fold.rowsGrow] in Hi|-*. rewrite Nat.add_0_r in Hi|-*. rewrite <-Bf.
 assert (P1:128<=P) by (clear -Big;lia).
 assert (Ok:lin3h97_row.rowOK d r x) by exact (conj P1 (conj Lu (conj HA (conj HB HC)))).
 assert (Ap:(AP P<rowPrice d r x)%Z) by (clear -Ta Tl;lia). assert (Em:x+S a=m) by (clear -Et Lt;lia).
 apply (lin3xy0_link.tall_gone d r x m a _ _ f lo hi R0 R1 Big Pl Ok Cl (digits_at Lt Ap) Em Gd La
  ltac:(rewrite St;exact T1) toll_pos Sp Bk Nf Lo Hi).
Qed.
Theorem rw_lean_any f : GoodE k j -> leans k j -> raisedOK k j -> f<>FV -> RW k j true f.
Proof.
 intros G L [Sv|Sp] Nf;[exact (rw_lean k j true f K J G L (fun _=>Sv))|].
 destruct G as (U13 & _ & F & Z0). intros lo hi Lo Hi. rewrite (kindE_lean k j L) in F,Hi|-*. cbn [erowG erowB enextS eFact] in F,Hi|-*. rewrite <-(next_lean (rU k j) _ eq_refl).
 pose proof F as (Jm & _ & _ & _ & _ & Last). pose proof (lean_date k j K J m F (le_n _) Last) as Ld. destruct (rok j) as (R0 & R1).
 pose proof (lin3ya8_z_xv4_link.band _ _ _ _ _ Ld) as (By & _).
 exact (lin3xy0_link.lean_gone d r x m (S j) Ld Sp (two_before ltac:(lia) Sp) (digits_at ltac:(lia) By) _ f lo hi R0 R1 Nf Lo Hi).
Qed.
End Row.
