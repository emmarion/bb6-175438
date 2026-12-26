(* lin3yb7_w_xz0_deep (stage lin3xz0): THE ROW OF THE LINE AT AN EVEN DATE WITH A HIGH PRICE: y at most AP, 15 A > 352 X, any table index.
   room_kind : date 2 mod 4, or the older word fits behind the short one (lowered charge at most 26.66 X; this is lin3yb7_w_xz0_high.high_kind with the second case added);
   cell_kind : date 0 mod 4, the collision cell 399.9 X < 15 A <= 472 X, front FV (lin3yb7_w_xz0_cell);
   deep_cases : at a date 0 mod 4 one of the two always holds.
   deep_law  : lin3yb1_kind.row_carry with 15 A > 352 X, not row_edge -> rowLaw n m b FALSE i, for both b.  Such a row does NOT carry: the cascade tape is a map of the free tail and is no ledger row.
   carryV    : the carry flag to use on the line: lin3yb7_w_xy2_kind.carryL and 15 A <= 352 X; deep_lawV: the law in that form.
   No level by itself, no cap, no width, no step bound, not a statement that the machine never halts. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3yb7_w_xz0_high lin3yb7_w_xz0_slot lin3yb7_w_xz0_cell lin3yb7_w_xz0_carry lin3xy4_cell lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka<=ka.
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
Hypothesis even_u : u mod 2=0.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (352*4^Z.of_nat P<15*chargeAt P y)%Z.
Local Notation e := (lin3yb7_w_xz0_high.stripOf P y).
Local Notation back := (fun P0=>lin3xu2_row.cascadeBack P0 (lin3yb7_w_xz0_high.stripOf P y)).
Let U13 : 13<=u := lin3yb7_w_xy2_lean.u13 n i h q Big.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Plain := lin3yb7_w_xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3yb7_w_xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3yb7_w_xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3yb7_w_xy2_lean.sizes d W xs h q R.
Let Clr := lin3yb7_w_xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Definition roomy : Prop := u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P e y)<=3999*4^Z.of_nat P)%Z.
Lemma over_top : (4^Z.of_nat P<=y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Hi as D. unfold lin3e772_index.chargeAt in D. clear - B D. lia. Qed.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Mny as C. pose proof over_top as D. clear - B C D. lia. Qed.
Lemma room_date m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> roomy -> lin3xx7_link.lowDate d r u m (S i) e.
Proof.
 intros Hm Z0 Room. destruct Szs as (Ap & Sp & Bg). destruct (lin3yb7_w_xy2_lean.scales n i d K I Ep Fh) as (H2 & H3). destruct (lin3yb7_w_xy2_lean.halfP d W xs h q R) as (H1 & H4 & H5).
 assert (E1:e<=1) by (unfold lin3yb7_w_xz0_high.stripOf;destruct (Z.leb _ _);clear;lia). pose proof Hi as Lo. unfold lin3e772_index.chargeAt in Lo.
 unfold lin3xx7_link.lowDate. cbv zeta.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3yb7_w_xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3yb7_w_xy2_lean.rdy n i d W xs h q El R Ra Li Co Dh Big m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[clear - Lo Sp;lia|]. split;[pose proof Cap as C;clear - C Ap Sp;lia|]. split.
 - split;[exact even_u|]. split;[exact Cap|]. split;[exact (conj (lin3yb7_w_xz0_high.strip_on P y Bg Ap Sp Cap Hi) Room)|]. split;[exact H2|]. split;[clear - E1 H3 H2 Bg;lia|]. split;[clear - E1 H1;lia|].
   exact (lin3yb7_w_xy2_lean.wind n i d W xs h q K I El Ep R Co Dh Big Fh Fc).
 - split;[exact (lin3yb7_w_xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0)|]. split;[exact (lin3yb7_w_xy2_lean.early n i d W xs h q K El Ek Ep R)|exact Clr].
Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Definition deepRear := lin3yb7_w_xz0_slot.slotRear d xs h q back.
Lemma room_read mg : roomy -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg (lin3xw4_link.deepFront u) deepRear.
Proof.
 intros Room R0 R1. pose proof (room_date D0 Lt Zero Room) as H. destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b & F & _ & Dr & Ff).
 pose proof (lin3xx7_link.low_slot d r u D0 (S i) e H) as Hs. pose proof (lin3xx7_link.row_mod d r u D0 (S i) e H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & Yp & _ & (_ & _ & (On & _) & H2 & N1 & N2 & Wd) & _).
 exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;clear;lia|]. split;[unfold lin3xw4_read.growD;destruct b;clear;lia|].
 intros q0 s Q1 Q2 Fr. unfold deepRear,lin3yb7_w_xz0_slot.slotRear,lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
 exact (lin3xx7_read.read_slot P (dh d) e y (proj1 Rg) (proj1 (proj2 Rg)) (proj1 (proj2 Plain)) X3 H2 N1 N2 Wd (Z.lt_le_incl _ _ Yp) Cap Hs On mg g b q0 s R0 R1 Dr Q1 Q2 Fr).
Qed.
Theorem room_kind : roomy -> lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm deepRear (lin3xw4_link.deepFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro Room. pose proof (room_date D0 Lt Zero Room) as H. pose proof (lin3xx7_link.old_intact d r u D0 (S i) e H) as Old. destruct (lin3xx7_link.slot_deep d r u D0 (S i) e H) as (js & g & b' & F & Fee & _).
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (On & _) & H2 & N1 & _ & Wd) & _). pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3yb7_w_xy2_lean.scales n i d K I Ep Fh) as (_ & H3).
 refine (lin3yb7_w_xz0_slot.slot_kind n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Big Zero Upm Pm Fh Cap over_top back (lin3xw4_link.deepFront u) _ _ (fun mg=>room_read mg Room)).
 - exact (lin3xx7_strip.low_walk d r u Viab Ra Dur Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap H2 e N1 Wd On).
 - exact (ex_intro _ js (ex_intro _ g (ex_intro _ b' (conj F Fee)))).
Qed.
(* THE COLLISION CELL *)
Hypothesis Q3 : q=3.
Lemma len_u : lin3e565_tail.thirdLength u=h.
Proof. rewrite Q3. unfold lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. symmetry. apply (Nat.div_unique _ _ _ 3);clear;lia. Qed.
Lemma cell_date : u mod 4=0 -> (15*chargeAt P y<=472*4^Z.of_nat P)%Z -> lin3xy4_cell.cellDate d r u D0 (S i).
Proof.
 intros M0 Up. pose proof (lin3yb7_w_xz0_slot.guards_at n i d W xs h q K El Ek Ep R Ra Li Co Dh Mny Big Cap over_top D0 Lt Zero) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
 destruct Szs as (Ap & Sp & Bg). destruct (lin3yb7_w_xy2_lean.scales n i d K I Ep Fh) as (H2 & H3). pose proof (lin3yb7_w_xz0_high.strip_on P y Bg Ap Sp Cap Hi) as On. unfold lin3yb7_w_xz0_high.stripOf in On. rewrite (proj2 (Z.leb_le _ _) Up) in On.
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|]. split;[exact A5|]. split;[clear - U13;lia|]. split;[exact A7|]. split;[exact A8|]. split;[exact A9|]. split.
 - split;[exact even_u|]. split;[exact Cap|]. split;[exact (conj On M0)|]. split;[exact H2|]. split;[clear - H3 H2 Bg;lia|]. split;[apply Nat.le_0_l|].
   exact (lin3yb7_w_xy2_lean.wind n i d W xs h q K I El Ep R Co Dh Big Fh Fc).
 - split;[exact A10|]. split;[exact (lin3yb7_w_xy2_lean.early n i d W xs h q K El Ek Ep R)|exact Clr].
Qed.
Theorem cell_kind : u mod 4=0 -> (15*chargeAt P y<=472*4^Z.of_nat P)%Z -> (3999*4^Z.of_nat P<150*chargeAt P y)%Z ->
 lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm (lin3yb7_w_xz0_slot.slotRear d xs h q (fun P0=>lin3xu2_row.cascadeBack P0 0)) FV ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intros M0 Up Dn. pose proof (cell_date M0 Up) as H. pose proof len_u as Lu.
 assert (Ph:u=thirdDate (lin3e565_tail.thirdLength u)+3) by (rewrite Lu,Q3;reflexivity).
 destruct (lin3xy4_cell.slot_cell d r u D0 (S i) H Ph) as (js & gf & F & Fee & _). pose proof (lin3xy4_cell.old_intact d r u D0 (S i) H) as Old.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (On & _) & H2 & N1 & _ & Wd) & _). pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3yb7_w_xy2_lean.scales n i d K I Ep Fh) as (_ & H3).
 refine (lin3yb7_w_xz0_slot.slot_kind n i d W xs h q D0 pm K I El Ek Ep R Ra Li Co Dh Mny Q Big Zero Upm Pm Fh Cap over_top (fun P0=>lin3xu2_row.cascadeBack P0 0) FV _ _ _).
 - exact (lin3xx7_strip.low_walk d r u Viab Ra Dur Old ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap H2 0 N1 Wd On).
 - do 3 eexists. exact (conj F Fee).
 - intros mg R0 R1. exact (lin3yb7_w_xz0_cell.cell_read ka i d r u D0 K7 I El Ek Ep Ph H (proj2 Big) Dn Up mg R0 R1).
Qed.
Lemma deep_cases : roomy \/ (15*chargeAt P y<=472*4^Z.of_nat P)%Z /\ (3999*4^Z.of_nat P<150*chargeAt P y)%Z.
Proof.
 destruct Szs as (Ap & Sp & Bg). pose proof Cap as C. unfold roomy,lin3yb7_w_xz0_high.stripOf. destruct (Z.leb_spec (15*chargeAt P y) (472*4^Z.of_nat P)) as [L|L].
 - destruct (Z_lt_ge_dec (3999*4^Z.of_nat P) (150*chargeAt P y)) as [T|T];[right;exact (conj L T)|]. left. right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. clear - T. lia.
 - left. right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. rewrite !lin3e774_residue.scaleS. change (4^Z.of_nat P)%Z with (scale P) in *. unfold lin3e772_index.chargeAt in *.
   replace (2*(4*scale P)+0)%Z with (2*scale P*4)%Z by ring. rewrite Z.div_mul by discriminate. clear - C Ap Sp. lia.
Qed.
End One.
Theorem deep_law n m b i : lin3yb1_kind.row_carry (level n) m i -> (352*4^Z.of_nat (lin3yb1_date.lSz (level n) i)<15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)))%Z -> ~lin3yb1_kind.row_edge (level n) m i -> lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros (Lt & Cap & Sl) Hi Ne d W xs pm F. set (ka:=level n) in *. set (u:=lin3yb1_date.lU ka m i) in *. set (D:=lin3yb1_date.lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & I) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & Big) & Zero & (Up & Pm) & _ & _ & Dk).
 assert (Fh:dh d=dh (rD ka i)) by tauto. assert (Fc:dc d=dc (rD ka i)) by tauto. clear Dk.
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (lin3e565_tail.thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu). pose proof (eq_ind_r (fun v=>lin3yb7_ready.dateOK (level n) (S i) v) Big Eu') as BigT.
 assert (Eg:u+2<D) by (destruct (le_lt_dec D (u+2)) as [E|E];[exfalso;apply Ne;exact (conj Lt (conj Cap E))|exact E]).
 assert (Pr:rowPrice d (xs 0) u=lin3yb1_date.lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lin3yb1_date.lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lin3yb1_date.lSz ka i) by exact Ep.
 assert (M0:u mod 4=0). { rewrite Eu,Sl. unfold lin3e565_seed.thirdDate. replace (9+4*lin3e565_tail.thirdLength u+3) with (0+(3+lin3e565_tail.thirdLength u)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
 assert (M2:u mod 2=0) by (clear - M0;pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 2 ltac:(discriminate));lia).
 rewrite <-Pr,<-Sz in Cap,Hi. assert (Upm:S u<pm) by lia.
 assert (G:exists o f,lin3yb7_w_xy2_lean.leanGives d xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm o f ((valueAt d (xs 0%nat) D 0<=AP (dP d))%Z \/ spentMark d (xs 0) D)).
 { pose proof (room_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G1. pose proof (cell_kind n i d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) D pm K I El Ek Ep R Ra Li Co Dh Mny Q BigT Zero) as G2.
   pose proof (deep_cases d W xs (lin3e565_tail.thirdLength u) (lin3yb1_date.sl u) R) as Dc. rewrite Eu' in G1,G2,Dc.
   destruct (Dc Cap) as [Rm|(L1 & L2)];do 2 eexists;[exact (G1 Upm Pm Fh Fc M2 Cap Hi Rm)|exact (G2 Upm Pm Fh Fc M2 Cap Hi Sl M0 L1 L2)]. }
 destruct G as (o & f & G). destruct (G (returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>f). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
Qed.
(* THE FLAG *)
Definition carryV (k m i:nat) : bool := lin3yb7_w_xy2_kind.carryL k m i && Z.leb (15*chargeAt (lin3yb1_date.lSz k i) (lin3yb1_date.lP k i (lin3yb1_date.lU k m i))) (352*4^Z.of_nat (lin3yb1_date.lSz k i)).
Theorem deep_lawV n m b i : lin3yb1_kind.row_carry (level n) m i -> (352*4^Z.of_nat (lin3yb1_date.lSz (level n) i)<15*chargeAt (lin3yb1_date.lSz (level n) i) (lin3yb1_date.lP (level n) i (lin3yb1_date.lU (level n) m i)))%Z -> ~lin3yb1_kind.row_edge (level n) m i ->
 lin3yb7_w_yb1_kindA.rowLaw n m b (carryV (level n) m i) i.
Proof. intros H Hi E. unfold carryV. rewrite (proj2 (Z.leb_gt _ _) Hi),andb_false_r. exact (deep_law n m b i H Hi E). Qed.
Lemma carryV_L k m i : carryV k m i=true -> lin3yb7_w_xy2_kind.carryL k m i=true. Proof. intro H. exact (proj1 (andb_prop _ _ H)). Qed.
