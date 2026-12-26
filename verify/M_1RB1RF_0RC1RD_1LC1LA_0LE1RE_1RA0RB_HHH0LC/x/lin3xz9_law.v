(* lin3xz9_law (stage lin3xz9): THE CARRY ROW AND THE COLLISION CELL ONE BEFORE THE DEADLINE, FOR THE ROWS rD k j (pinch, fold, child), j + 5 <= k, as states lin3xz1_state.AnyF.
     carry_one : date 0 mod 4, date + 1 = deadline, 15 A <= 352 X  ->  AnyF k j true carryBody carryNx;   carryNx: exit FE, but F1 from F1 when the deadline is not raised;
     cell_one1 : date 0 mod 4, date + 1 = deadline, 399.9 X < 15 A <= 472 X  ->  AnyF k j false cellBody (FV always);
     carry_state : carry_one with what a carrying state shows besides (date, price, exit FE under a tied row), from the NAMED gap premise NoTieAbove k j.
   The laws over any row are lin3xz6_carry and lin3xz6_cell; here only the premises.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz9_gate lin3xz6_carry lin3xz6_cell lin3xz1_state lin3xz1_walk lin3xy4_rows lin3xy4_raise lin3xz4_num lin3xy4_law lin3xw7_ready lin3xw4_row lin3xw4_res lin3xu2_seed lin3e305_room lin3xu0_row lin3xv6_link lin3xy0_row lin3e768_pass lin3e570_slots lin3e565_seed lin3e565_tail lin3e729_caller lin3xw4_visit lin3xu2_row lin3e766_roll lin3h78_wide lin3w11_rows lin3e772_index lin3e774_residue lin3e671_law lin3f27_link lin3e9_unit lin3xs6_z_f10_guard lin3xi2_spent.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation AP := lin3e9_unit.AP.
Local Notation AnyF := lin3xz1_state.AnyF.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Opaque lin3e570_row.rowPrice lin3e570_slots.feeAt tollL lin3e671_law.rootDate lin3e729_caller.returnFields lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e766_roll.afterPasses.
Lemma even4 u : u mod 4=0 -> u mod 2=0.
Proof. intro M. pose proof (Nat.div_mod_eq u 4). replace u with (2*(u/4)*2) by lia. apply Nat.Div0.mod_mul. Qed.
Definition carryNx (b:bool) (f:lin3f27_link.front) : lin3f27_link.front := if b then FE else lin3xz1_walk.edgeF FE F1 f.
Definition slotGap k j : N := lin3e768_pass.backGap (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j)) (lin3e570_slots.feeAt (rD k j) (rR k j) (thirdDate (thirdLength (rU k j)))).
Definition carryBody k j (b:bool) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) (lim k j b) (trailRuns [slotGap k j] T).
Section Carry.
Variables n0 j:nat.
Local Notation k := (level (S n0)).
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Hypothesis W : lin3xz9_gate.edgeWide k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (rowPrice (rD k j) (rR k j) (rU k j)).
Lemma carry_cap : (y<=AP P)%Z.
Proof.
 pose proof W as (_ & _ & _ & Ch). pose proof (proj1 (lin3xu0_row.row_reg k j K ltac:(lia))) as Rg. pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rg)) as Sp.
 unfold lin3e772_index.chargeAt in Ch. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem carry_one : AnyF k j true (carryBody k j) carryNx.
Proof.
 pose proof W as (M4 & Ed & X12 & Ch). pose proof (even4 _ M4) as Ev. pose proof carry_cap as Cap. pose proof (lin3xz9_gate.date49 k j K J5) as U49.
 pose proof (lin3xz9_gate.plain_edge k j K J5 Ed Cap) as Pn. pose proof (lin3xz9_gate.under k j K J5 Cap) as Tl. destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[lia|]. split;[lia|]. split.
 { intros A R U z c0 Fl Wv Cd St Rt. destruct (lin3xz9_gate.gates (S n0) j K J5 W) as (Tp & Sl & Rm & Snt & Sz). cbn [lin3xz1_state.Child] in Cd. rewrite <-Snt,Sz in Cd.
   rewrite <-Ed in Wv. destruct (lin3xz6_carry.carry_visit1 d r u (S j) Pn M4 A R U z c0 (lin3xz9_gate.over1 (S n0) j K J5 W) Tp Sl Rm Cd Fl Wv St Rt) as (dst & Run & Out).
   exists dst. split;[exact Run|]. unfold carryBody. cbn [lim]. rewrite <-Ed. exact Out. }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K ltac:(lia) ltac:(lia) (trailRuns [slotGap k j] T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi. unfold carryBody,carryNx. destruct b;cbn [lim] in Hi|-*;rewrite <-Ed in Hi|-*.
   - destruct (Rs eq_refl) as ([Sv|Sp] & Nf).
     + exact (lin3xz9_gate.saved_edge k j K J5 Ed Cap Ev _ FE _ fr lo hi Sv (lin3xz6_carry.carry_slot d r u (S j) Pn M4 Ch _ R0 R1) R0 R1 Lo Hi).
     + rewrite <-Ed in Sp. exact (lin3xz6_carry.carry_raised d r u (S j) Pn M4 Ch _ fr lo hi Sp (lin3xz9_gate.digit_edge k j K J5 Ed Ev) Nf R0 R1 Lo Hi).
   - exact (lin3xz6_carry.carry_walk d r u (S j) Pn M4 Ch _ fr lo hi R0 R1 Lo Hi). }
 split;[intros _;split;[exact (lin3xz9_gate.wide_raises (S n0) j K J5 W ltac:(lia))|intros [|] [| |];discriminate]|].
 split;[|intros M3;lia]. intros E T. unfold carryBody. generalize (trailRuns [slotGap k j] T). intro T'. clear -K E Ed Tl. subst j. exact (lin3xy4_rows.rear_any n0 T' K ltac:(lia) Tl).
Qed.
(* THE GAP: the row above is tied; its raised runs are then read from the exit front F1 when this row was entered on F1 *)
Definition NoTieAbove (k j:nat) : Prop := rU k (S j)<>rM k (S j).
Theorem carry_state : NoTieAbove k j -> AnyF k j true (carryBody k j) carryNx /\ u mod 4=0 /\ (y<tollL P)%Z /\ (rU k (S j)=rM k (S j) -> forall b f,carryNx b f=FE).
Proof.
 intro N. split;[exact carry_one|]. split;[exact (proj1 W)|]. split;[exact (lin3xz9_gate.under k j K J5 carry_cap)|]. intro E. destruct (N E).
Qed.
(* what holds under a tied row *)
Theorem carry_fronts b f : b=true \/ f<>F1 -> carryNx b f=FE.
Proof. intros [->|N];[reflexivity|]. destruct b,f;try reflexivity. destruct (N eq_refl). Qed.
End Carry.
Definition cellRow k j : Prop := rU k j mod 4=0 /\ S (rU k j)=rM k j /\
 (3999*4^Z.of_nat (dP (rD k j))<150*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j)))%Z /\
 (15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=472*4^Z.of_nat (dP (rD k j)))%Z.
Definition cellSlot k j : list run -> list run := lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) (rD k j) (rowPrice (rD k j) (rR k j) (rU k j)) (lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j)).
Definition cellBody k j (b:bool) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) (lim k j b) (cellSlot k j T).
Section Cell.
Variables k j:nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Hypothesis W : cellRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (rowPrice (rD k j) (rR k j) (rU k j)).
Lemma cell_cap : (y<=AP P)%Z.
Proof.
 pose proof W as (_ & _ & _ & Ch). pose proof (proj1 (lin3xu0_row.row_reg k j K ltac:(lia))) as Rg. pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rg)) as Sp.
 unfold lin3e772_index.chargeAt in Ch. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem cell_edge : lin3xz6_cell.edgeCell d r u (S j).
Proof.
 pose proof W as (M4 & Ed & Lo & Hi). pose proof cell_cap as Cap. pose proof (lin3xz9_gate.date49 k j K J5) as U49. pose proof (lin3xw4_row.row_scale k j K ltac:(lia)) as (H2 & H3).
 pose proof (lin3xz9_gate.plain_edge k j K J5 Ed Cap) as (A1 & A2 & A3 & A4 & _ & _ & A5 & A6). destruct (A3 ltac:(lia)) as (_ & _ & _ & _ & _ & Mk).
 unfold lin3e772_index.chargeAt in Lo,Hi. unfold lin3xz6_cell.edgeCell. cbv zeta. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)) as X0.
 pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 A1))) as Sp.
 split;[exact A1|]. split;[exact A2|]. split;[rewrite (lin3xu0_row.row_kap k j K ltac:(lia));exact (lin3e305_room.kap_all k (S j) ltac:(lia))|]. split;[exact A3|]. split;[exact A4|]. split;[exact M4|].
 split;[refine (lin3xu0_row.over_quarter k j _ K ltac:(lia) _);lia|]. split;[exact Lo|]. split;[exact Hi|]. split;[exact H2|]. split;[lia|].
 split;[apply (lin3xw4_res.row_windowed k j y K ltac:(lia));exact (Mk u (u/2) (le_n _) (le_n _))|]. split;[exact A5|exact A6].
Qed.
(* the date premise of lin3xz6_cell.cell_apart, at the date u - 2 of the fee *)
Lemma fee_far : u mod 4=0 -> (Z.of_nat k+Z.of_nat j+6<=2^Z.of_nat (S j)*Z.of_nat (S (thirdDate (thirdLength u))-S (thirdDate (thirdLength u))/2))%Z.
Proof.
 intro M4. pose proof (lin3xz9_gate.date49 k j K J5) as U49. pose proof (lin3xi2_spent.date40 _ M4 ltac:(lia)) as Ph. set (t:=thirdDate (thirdLength u)) in *.
 pose proof (lin3xw7_ready.floor52 k (k-7) j ltac:(lia) J5) as F.
 assert (D1:22*4^(k-5-j)<=S t-S t/2) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));pose proof (Nat.div_mod_eq (S t) 2);lia).
 set (a:=k-5-j) in *.
 assert (E1:(Z.of_nat j+1<=2^Z.of_nat j)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
 assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+j) by lia.
 eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (proj1 (Nat2Z.inj_le _ _) D1)]].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E4:(2^Z.of_nat j*1<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem cell_free : lin3xz6_cell.apart d r u.
Proof.
 pose proof cell_edge as E. pose proof (lin3xz6_cell.band _ _ _ _ E) as (Lo & Hi). pose proof W as (M4 & _).
 exact (lin3xz6_cell.cell_apart k j d r u (S j) K ltac:(lia) (lin3xu0_row.row_lam k j K ltac:(lia)) (lin3xu0_row.row_kap k j K ltac:(lia)) (lin3xu0_row.row_size k j K ltac:(lia)) (lin3xz6_cell.cell_one _ _ _ _ E) (fee_far M4) Lo Hi).
Qed.
End Cell.
Theorem cell_one1 n0 j : let k:=level (S n0) in 7<=k -> j+5<=k -> cellRow k j -> AnyF k j false (cellBody k j) (fun _ _=>FV).
Proof.
 intros k K J5 W. pose proof W as (M4 & Ed & _). pose proof (even4 _ M4) as Ev. pose proof (cell_cap k j K J5 W) as Cap. pose proof (lin3xz9_gate.date49 k j K J5) as U49.
 pose proof (cell_edge k j K J5 W) as E. pose proof (cell_free k j K J5 W) as Ap. pose proof (lin3xz9_gate.under k j K J5 Cap) as Tl. destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[lia|]. split;[lia|]. split.
 { intros A R U z c0 Fl Wv Cd St Rt. cbn [lin3xz1_state.Child] in Cd. subst U. rewrite <-Ed in Wv.
   destruct (lin3xz6_cell.cell_visit1 _ _ _ _ E A R z c0 Fl Wv St Rt) as (dst & Run & Out). exists dst. split;[exact Run|]. unfold cellBody. cbn [lim]. rewrite <-Ed. exact Out. }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K ltac:(lia) ltac:(lia) (cellSlot k j T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi. unfold cellBody. destruct b;cbn [lim] in Hi|-*;rewrite <-Ed in Hi|-*.
   - destruct (Rs eq_refl) as ([Sv|Sp] & Nf).
     + exact (lin3xz9_gate.saved_edge k j K J5 Ed Cap Ev _ FV _ fr lo hi Sv (lin3xz6_cell.cell_slot _ _ _ _ E Ap _ R0 R1) R0 R1 Lo Hi).
     + rewrite <-Ed in Sp. exact (lin3xz6_cell.cell_raised1 _ _ _ _ E Ap _ fr lo hi Sp (lin3xz9_gate.digit_edge k j K J5 Ed Ev) Nf R0 R1 Lo Hi).
   - exact (lin3xz6_cell.cell_walk1 _ _ _ _ E Ap _ fr lo hi R0 R1 Lo Hi). }
 split;[discriminate|]. split;[|intros M3;fold k in M4;lia]. intros Z0 T. unfold cellBody. generalize (cellSlot k j T). intro T'. clear -K Z0 Ed Tl. subst j. exact (lin3xy4_rows.rear_any n0 T' K ltac:(fold k;lia) Tl).
Qed.
