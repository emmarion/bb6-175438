(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e259_to_i38_budget e305_to_e311_small
 e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap
 e725_space_to_space e732_to_v12_mid e766_to_xt2_walk e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall ex6u_to_xt1_lroot exv_to_exv_rows
 exv_to_xy0_read exw_to_xz3_num f17_to_h93_rows h32_to_x21_row h68_to_x12_v_i40_rows x06_to_xy2_step x12_to_yb7_date xd0_to_zg_restnum xf1_to_xz3_deep
 xf4_to_xz5_price xs7_to_xw4_visit xv4_to_ya4_high0 xy1_to_yb1_tied xy9_clock_to_clock xz1_to_xz1_band xz3_adic_to_inst.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rD := lin3xu0_row.rD.

Module lin3zg_frame.
(* What every law of a row takes from lin3yb1_kindA.rowFacts, once.
   farTwo : the deadline is two dates after the row's own one at least; at exactly two, row three and up (1 <= i: then the pass itself ends at the deadline).
   edge_far : an unpaid row off lin3yb1_kind.row_edge is farTwo.   row_frame : room for the second date, the split of the date, the price as the line's number, an eighth of a top, the window of the price, price < toll. *)
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3e35_kap.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation rowPrice := lin3e570_row.rowPrice.
Definition farTwo (k m i:nat) : Prop := lU k m i+2<lM k m i \/ 1<=i /\ lM k m i=lU k m i+2.
Lemma edge_far k m i : lU k m i<lM k m i -> (lP k i (lU k m i)<=AP (lSz k i))%Z -> ~lin3yb1_kind.row_edge k m i -> farTwo k m i.
Proof. intros L C E. left. destruct (le_lt_dec (lM k m i) (lU k m i+2)) as [H|H];[exfalso;apply E;exact (conj L (conj C H))|exact H]. Qed.
Theorem row_frame n m i d W xs pm : lin3yb1_kindA.rowFacts n m i d W xs pm -> farTwo (level n) m i ->
 let k:=level n in let u:=lU k m i in let v:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+sl u in
 (S u<pm /\ u+2<=lM k m i) /\ (0<W)%Z /\ (sl u<=3 /\ v=u /\ lin3yb7_ready.dateOK k (S i) v) /\ (rowPrice d (xs O) u=lP k i u /\ dP d=lSz k i) /\
 (4^Z.of_nat (dP d)<=8*rowPrice d (xs O) u)%Z /\ lin3xu2_seed.windowed (dP d) (dh d) (rowPrice d (xs O) u) /\ ((lP k i u<=AP (lSz k i))%Z -> (rowPrice d (xs O) u<lin3e227_upper.tollL (dP d))%Z).
Proof.
 intros F Far. cbv zeta. unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F. set (k:=level n) in *. set (u:=lU k m i) in *.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & Pd).
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK k (S i) v) Big (eq_sym Eu)) as BigT.
 assert (Pr:rowPrice d (xs O) u=lP k i u).
 { change (lin3e573_order.valueAt d (xs O) u (u/2)=lP k i u). exact (lin3yb1_rect.value_is k i d (xs O) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lSz k i) by exact Ep.
 split;[|split;[pose proof (lin3w11_mass.massR_pos k i ltac:(clear - K;lia));lia|split;[exact (conj Q (conj (eq_sym Eu) BigT))|split;[exact (conj Pr Sz)|split;[|split]]]]].
 - destruct Far as [E|(I1 & E)];fold k u in E;[clear - E Pm;lia|]. specialize (Pd I1). clear - E Pd. fold u in E. lia.
 - rewrite Pr,Sz. destruct (proj1 (proj2 (lin3yb1_date.date_line k m i))) as [E|E];[exfalso;destruct Far as [G|(_ & G)];unfold u,k in *;lia|]. exact (lin3yb1_kind.eighth _ (lin3yb1_date.lCeil k i) _ (lin3w11_rows.size_ge k i ltac:(clear - K;lia)) eq_refl E).
 - pose proof (lin3xy2_lean.wind n i d W xs (lin3e565_tail.thirdLength u) (sl u) K I El Ep R Co Dh BigT Fh Fc) as Wd. rewrite <-Eu in Wd. exact Wd.
 - rewrite <-Pr,<-Sz. intro Cap. destruct (lin3xy2_lean.sizes d W xs _ _ R) as (Fa & Sp & _). pose proof (lin3h78_wide.toll_form _ (proj1 (lin3xy2_lean.RA d W xs _ _ R))) as Ft. clear - Cap Fa Ft Sp. lia.
Qed.
End lin3zg_frame.

Module lin3xz0_high.
(* The spent row with a high price on the line, as a row law of lin3yb1_kindA.
   high_kind : one row given by its rectangle, date 2 mod 4, price y at most AP, 15 A > 352 X: row end, one visit more, the walk at the deadline, and one
   date past it with marker 0 saved or spent. The tape is strip 0 (15 A <= 472 X) or strip 1 of lin3xx7_link; it is a map of the free tail, not a rowD.
   high_law : lin3yb1_kind.row_high2 and farTwo (so u + 2 < D) -> rowLaw n m b false i, for both b. *)
(* the strip of a price: 0 up to 472 X / 15, else 1 *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape
 lin3xy2_rows.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Definition stripOf (P:nat) (y:Z) : nat := if Z.leb (15*chargeAt P y) (472*4^Z.of_nat P) then 0 else 1.
Lemma strip_on P y : 976<=P -> AP P=(8*4^Z.of_nat P-3*Z.of_nat P-12)%Z -> (65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z -> (y<=AP P)%Z -> (352*4^Z.of_nat P<15*chargeAt P y)%Z -> lin3xu2_core.onStrip P (stripOf P y) y.
Proof.
 intros Big Ap Sp Cap Lo. assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
 unfold stripOf,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change (4^Z.of_nat P)%Z with (scale P) in *.
 destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia.
Qed.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis M4 : u mod 4=2.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (352*4^Z.of_nat P<15*chargeAt P y)%Z.
Local Notation e := (stripOf P y).
Local Notation back := (fun P0=>lin3xu2_row.cascadeBack P0 (stripOf P y)).
Definition highRear : list run->list run := fun T=>lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 (stripOf (dP d) (rowPrice d (xs 0) (thirdDate h+q)))) d y (returnFields d r u) T.
Let U13 : 13<=u := lin3xy2_lean.u13 n i h q Big.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3xy2_lean.sizes d W xs h q R.
Let Clr := lin3xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Lemma even_u : u mod 2=0.
Proof. pose proof M4 as E. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate)). lia. Qed.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Mny as C. pose proof Hi as D. unfold lin3e772_index.chargeAt in D. clear - B C D. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof. split;[exact Upm|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money). Qed.
Lemma high_date m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xx7_link.lowDate d r u m (S i) e.
Proof.
 intros Hm Z0. destruct Szs as (Ap & Sp & Bg). destruct (lin3xy2_lean.scales n i d K I Ep Fh) as (H2 & H3). destruct (lin3xy2_lean.halfP d W xs h q R) as (H1 & H4 & H5).
 assert (E1:e<=1) by (unfold stripOf;destruct (Z.leb _ _);clear;lia). pose proof Hi as Lo. unfold lin3e772_index.chargeAt in Lo.
 unfold lin3xx7_link.lowDate. cbv zeta.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3xy2_lean.rdy n i d W xs h q El R Ra Li Co Dh Big m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[clear - Lo Sp;lia|]. split;[pose proof Cap as C;clear - C Ap Sp;lia|]. split.
 - split;[exact even_u|]. split;[exact Cap|]. split;[exact (conj (strip_on P y Bg Ap Sp Cap Hi) (or_introl M4))|]. split;[exact H2|]. split;[clear - E1 H3 H2 Bg;lia|]. split;[clear - E1 H1;lia|].
   exact (lin3xy2_lean.wind n i d W xs h q K I El Ep R Co Dh Big Fh Fc).
 - split;[exact (lin3xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R)|exact Clr].
Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Lemma high_turns : turnsTo d r u highRear.
Proof.
 pose proof (high_date D0 Lt Zero) as H. intros T z j G a b _ EF. unfold highRear. pose proof (lin3xx7_link.old_intact d r u D0 (S i) e H) as Old.
 destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b' & F & Fee & _). pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (On & _) & H2 & N1 & _ & Wd) & _).
 pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3xy2_lean.scales n i d K I Ep Fh) as (_ & H3).
 rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
 refine (lin3xx7_strip.deep_turn d r u Viab Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap back js g b' T _ Fee).
 exact (lin3xx7_strip.low_walk d r u Viab Ra Dur Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap H2 e N1 Wd On).
Qed.
Lemma high_read mg : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xw4_link.deepFront u) highRear.
Proof.
 intros R0 R1. pose proof (high_date D0 Lt Zero) as H. destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b & F & _ & Dr & Ff).
 pose proof (lin3xx7_link.low_slot d r u D0 (S i) e H) as Hs. pose proof (lin3xx7_link.row_mod d r u D0 (S i) e H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & Yp & _ & (_ & _ & (On & _) & H2 & N1 & N2 & Wd) & _).
 exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;clear;lia|]. split;[unfold lin3xw4_read.growD;destruct b;clear;lia|].
 intros q0 s Q1 Q2 Fr. unfold highRear,lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
 exact (lin3xx7_read.read_slot P (dh d) e y (proj1 Rg) (proj1 (proj2 Rg)) (proj1 (proj2 Plain)) X3 H2 N1 N2 Wd (Z.lt_le_incl _ _ Yp) Cap Hs On mg g b q0 s R0 R1 Dr Q1 Q2 Fr).
Qed.
Theorem high_kind : lin3xy2_lean.leanGives d xs h q D0 pm highRear (lin3xw4_link.deepFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. pose proof (high_date D0 Lt Zero) as H. pose proof (proj2 (proj2 Szs)) as Bg.
 split;[exact (turn_end d r h q pm v highRear Q (lin3xy1_one.fund_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl Q) (keep_u _) high_turns)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1). exact (lin3xx7_link.low_walk_row d r u D0 (S i) e H mg fr lo hi R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (lin3xx7_link.low_walk_row d r u (S D0) (S i) e (high_date (S D0) ltac:(pose proof Lt as X;clear - X;lia) _) mg fr lo hi R0 R1 (lin3xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     exact (lin3xx7_law.gone_gen d r u D0 Bg Plain Ra Li ltac:(clear - U13;lia) Lt Clr (lin3xx7_link.layers d r u D0 (S i) e H) Sp (lin3xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;clear - X U13;lia) Au Sp) Dg T0
       highRear _ mg fr lo hi (high_read mg R0 R1) R0 R1 (Nf eq_refl) (lin3xy2_lean.floor_low d mg lo L1) L2).
Qed.
End One.
(* The row law *)
Theorem high_law n m b i : lin3yb1_kind.row_high2 (level n) m i -> lin3zg_frame.farTwo (level n) m i -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros (Lt & Cap & Sl & Hi) Far d W xs pm F. pose proof (lin3zg_frame.row_frame _ _ _ _ _ _ _ F Far) as Fr. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F,Fr. fold ka u D in F,Fr.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & _).
 destruct Fr as ((Upm & Eg) & Mp0 & (Q & Eu' & BigT) & (Pr & Sz) & V8 & Wd & Lw).
 assert (M4:u mod 4=2). { rewrite <-Eu',Sl. unfold lin3e565_seed.thirdDate. replace (9+4*lin3e565_tail.thirdLength u+1) with (2+(2+lin3e565_tail.thirdLength u)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 pose proof (high_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G. rewrite Eu' in G.
 specialize (G Upm Pm Fh Fc M4 ltac:(rewrite Pr,Sz;exact Cap) ltac:(rewrite Pr,Sz;exact Hi)).
 set (o:=highRear d xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u)) in *. destruct (G (returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>lin3xw4_link.deepFront u). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
Qed.
End lin3xz0_high.

Module lin3xz5_adic.
(* The line's row prices are in lin3xz3_num.adicAt. deck_adicAt : any deck with the size, factor and shift of row i, i + 5 <= k, any start, a date far
   enough (lin3xz5_price.farAt; every line row has it, date_far). *)
Import lin3e41_tow.
Section Deck.
Variables (k i:nat) (d:ldat) (r:Z).
Hypothesis K : 7<=k.
Hypothesis I : i+5<=k.
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S i)).
Theorem deck_adicAt u : lin3xz5_price.farAt k i u -> lin3xz3_num.adicAt (dP d) (lin3xz3_adic.floorR k i) (lin3e570_row.rowPrice d r u).
Proof. intro F. unfold lin3xz5_price.farAt in F. apply lin3xz3_adic.row_adicAt2;try assumption;lia. Qed.
End Deck.
End lin3xz5_adic.

Module lin3xz7_band.
(* The line's row law for a missed row on an even date below 8.67 X, over lin3yb1_kindA.
   band_kind : lin3xz7_kind.slot_gives with the slot of lin3xz3_band (bandSlot, bandFront; floor f = lin3xz3_adic.floorR k i); the turn by band_turn, the
   price in adicAt by lin3xz5_adic. band_law : row_miss, even date, 100 price < 867 X -> rowLaw n m b false i, for b = true too with marker 0 spent at
   the deadline. *)
Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3b2_rle lin3e570_row lin3xy2_tape lin3xy2_rows.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation valueAt := lin3e573_order.valueAt.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Local Notation f := (lin3xz3_adic.floorR (level n) i).
Hypothesis K : 9<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT ka (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Over : (AP P<y)%Z.
Hypothesis Lo : (100*y<867*4^Z.of_nat P)%Z.
Hypothesis Ev : u mod 2=0.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let I4 : i+4<=ka. Proof. clear - I. lia. Qed.
Let Viab := lin3xy2_lean.Vi d W xs h q R.
Let Rg := lin3xy2_lean.RA d W xs h q R.
Let Plain := lin3xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3xz7_kind.marked n i d W xs h q El R Co Dh Rdy.
Lemma window : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (Marked u (u/2) (le_n _) (le_n _)) as X. change (valueAt d r u (u/2)) with y in X. rewrite Fh,Fc in X.
 pose proof (lin3xw4_res.row_windowed ka i y (PeanoNat.Nat.lt_le_incl _ _ K7) I4 X) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) I4),<-Ep in H. exact H.
Qed.
Lemma in_band : lin3xz3_band.bandRow d r u (S i) f.
Proof.
 unfold lin3xz3_band.bandRow. cbv zeta. pose proof (lin3xy2_lean.scales n i d K I4 Ep Fh) as (H2 & _).
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3xz7_kind.ready n i d W xs h q El R Ra Li Co Dh Rdy (S u))|]. split;[pose proof U13 as U;clear - U;lia|].
 split;[exact (lin3xz7_kind.money d W xs h q R Mny Over)|]. split;[exact Over|]. split;[exact Lo|]. split;[|exact (lin3xy2_lean.early n i d W xs h q K El Ek Ep R)].
 split;[exact Ev|]. split;[exact H2|]. split;[unfold lin3xz3_adic.floorR;pose proof Dh as X;clear - X;lia|]. split;[exact window|].
 exact (lin3xz5_adic.deck_adicAt ka i d r K7 I (proj1 Viab) El Ek Ep u Far).
Qed.
Definition bandS : list run->list run := lin3xz3_band.bandSlot f d r u.
Lemma band_turns : turnsTo d r u bandS.
Proof.
 intros T z j G a b _ EF. unfold bandS,lin3xz3_band.bandSlot. pose proof (lin3xy2_lean.scales n i d K I4 Ep Fh) as (H2 & H3).
 destruct (lin3xz3_band.band_fee d r u (S i) f in_band) as (js & g & b' & F & Fee). rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
 exact (lin3xw4_visit.deep_turn d r u Viab Ra ltac:(pose proof U13 as U;clear - U;lia) ltac:(clear - H2 H3;lia) (lin3xz3_band.land d r u (S i) f in_band) _ js g b' T (lin3xz3_band.band_turn d r u (S i) f in_band) Fee).
Qed.
Theorem band_kind : lin3xy2_lean.leanGives d xs h q D0 pm bandS (lin3xz3_band.bandFront P y u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 apply (lin3xz7_kind.slot_gives n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Rdy U13 Zero Upm Pm Over);[exact band_turns| |].
 - intros mg R0 R1. exact (lin3xz3_band.band_slot d r u (S i) f in_band mg R0 R1).
 - intros m Hm Mk. exact (lin3xz3_band.band_layers d r u (S i) f in_band m Hm Mk).
Qed.
End One.
Local Notation lU := lin3yb1_date.lU.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Theorem band_law n m b i : i+5<=level n -> lin3xz7_high.topAt (level n) m -> lin3xz7_high.farRow (level n) m i -> lin3yb1_kind.row_miss (level n) m i -> lU (level n) m i mod 2=0 ->
 (100*lP (level n) i (lU (level n) m i)<867*4^Z.of_nat (lSz (level n) i))%Z -> lin3yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp Fr (_ & Ov & _) Ev Lo. apply lin3xz7_high.row_kind;[exact I5|exact Tp|exact Fr|].
 intros d W xs h q D pm ka u Eu _ K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Fh Fc Pr Sz. subst ka. rewrite <-Pr,<-Sz in Ov,Lo. rewrite <-Eu in Ev.
 do 2 eexists. exact (band_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Fh Fc Ov Lo Ev).
Qed.
End lin3xz7_band.
