From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e122_to_i44_rear
 e131_to_f79_base e15_to_e17_bval e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows
 e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e516_to_e581_gate e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e84_to_e734_frozen e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 h17_to_x17_mark h95_to_xx3_read xe2_to_xy4_adic xw4_to_xw4_even xx3_to_yb1_mslot xy4_to_xz6_num.
From BusyCoq Require BB62 TM.
From L3 Require lin3b1_jump lin3e105_skel lin3k_phi lin3xw4_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e93_sweep.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e725_tag lin3f10_guard lin3f27_link lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt p4.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
(* The even band AP .. 8.67 X of any row: one law without an exception. The row is an argument (d, r), with its date x and a last date m.
   bandRow : the premises: the row and its date, no last date, no marker before one. It asks lin3xz3_num.adicAt on the price.
   bandSlot, bandFront : the tape left in the slot and the exit front, by name (bandBack f, f = the polynomial floor).
   band_reads : the slot read at every margin by either register (lin3xu3_core.eRead); strip_fee, train_fee : what its fee pays; band_turn : the visit, x < m;
   strip_at, lin3xz3_deep.deep_facts (15 A <= 512 X: a strip S n with S n + f <= P) and fall_nums (above: a whole train after P - f drops): the cascade
   numbers by themselves. *)
(* the strip of a price on S 1 .. S N, by search *)
Fixpoint pick P (y:Z) (N:nat) : nat := match N with 0 => 0 | S M => if Z.leb (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S M)))) then pick P y M else S M end.
Lemma pick_on P y N : (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P 1)<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))%Z -> pick P y N<=N /\ lin3xu2_core.onStrip P (S (pick P y N)) y.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - split;[apply le_n|exact (conj Lo Hi)].
 - cbn [pick]. destruct (Z.leb_spec (8*scale P) (15*(lin3e775_seed.lowStart P y+lin3xu2_seed.raise P (S (S N))))) as [A|A].
   + destruct (IH A) as (L & O). split;[lia|exact O].
   + split;[lia|exact (conj A Hi)].
Qed.
(* Either a strip or a whole train, for the odd case at the root
   and the even case above the root. *)
Local Notation chargeAt := lin3e772_index.chargeAt.
Lemma strip_of P f y : lin3e38_sz.RegSz P -> lin3xz3_num.adicAt P f y ->
 (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z -> (15*chargeAt P y<=512*scale P)%Z -> S (pick P y (P-f-1))+f<=P /\ lin3xu2_core.onStrip P (S (pick P y (P-f-1))) y.
Proof.
 intros Rg adic Ov Up. pose proof (lin3w11_rows.size_pow _ (proj1 Rg)) as S0. destruct (proj1 adic) as (_ & F1 & F2 & _). pose proof (Nat.div_mod_eq P 2).
 pose proof (lin3xz3_num.below_empty P f y adic) as N. change (4^Z.of_nat P)%Z with (scale P) in *.
 destruct (pick_on P y (P-f-1)) as (N1 & O).
 - cbn [lin3xu2_seed.raise]. rewrite lin3e774_residue.scaleS. unfold lin3e775_seed.lowStart,chargeAt. lia.
 - pose proof (lin3xu2_seed.raise_closed (S (S (P-f-1))) P ltac:(lia)) as C. replace (S P-S (S (P-f-1))) with f in C by lia. rewrite lin3e774_residue.scaleS in C.
   unfold lin3e775_seed.lowStart. lia.
 - split;[lia|exact O].
Qed.
Lemma falls_of P f h y : lin3xz3_num.adicAt P f y -> lin3e38_sz.RegSz P -> P mod 4=0 ->
 2<=h -> h<f -> lin3xu9_cast.fam lin3e774_land.good P h y ->
 (exists a b G,lin3xu2_core.highSlot P y a b G) -> (0<=y<=9*scale P)%Z ->
 (512*scale P<15*chargeAt P y)%Z -> lin3xx3_deep.deepFall P f y.
Proof.
 intros adic Rg Mod H2 Hf fam_at high_slot price_nine Hi. assert (Dc:lin3xx3_deep.deepFall P f y \/ ~lin3xx3_deep.deepFall P f y).
 { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
 destruct Dc as [D|D];[exact D|exfalso]. destruct high_slot as (a & b & G & Sl). destruct (proj1 adic) as (_ & F1 & F2 & _). pose proof (Nat.div_mod_eq P 2).
 destruct (lin3xx3_deep.deep_window P f h y a b G (proj1 adic) Rg Mod H2 ltac:(lia) fam_at Sl Hi price_nine D) as (t & T & Wi).
 refine (lin3xz3_num.above_empty P f y adic t T _ Wi). change (4^Z.of_nat P)%Z with (scale P). lia.
Qed.
(* The named tape and front.  low side: 15 A <= 512 X *)
Definition lowSide P (y:Z) : bool := Z.leb (15*lin3e772_index.chargeAt P y) (512*scale P).
Definition bandBack (f P:nat) (y:Z) (g:N) (R:list run) : list run := if lowSide P y then lin3xu2_row.highBack P (pick P y (P-f-1)) y g R else lin3xu2_row.leanBack P (P-f-1) y g R.
Definition bandFront P (y:Z) (x:nat) : lin3f27_link.front := if lowSide P y then lin3xw4_link.deepFront x else lin3xw4_link.trainFront x.
Definition bandSlot (f:nat) d r (x:nat) : list run->list run := lin3xw4_visit.deepSlot (bandBack f) d (lin3e570_row.rowPrice d r x) (lin3e729_caller.returnFields d r x).
(* The premises: no last date *)
Definition bandRow d r (x i f:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\
 (dM d<y)%Z /\ (AP P<y)%Z /\ (100*y<867*X)%Z /\
 (x mod 2=0 /\ 2<=dh d /\ dh d<f /\ lin3xu2_seed.windowed P (dh d) y /\ lin3xz3_num.adicAt P f y) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)).
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma ready m : lin3e729_row.readyRow d r i x m.
Proof. pose proof H as (_ & _ & _ & Rd & _). intros _. exact (Rd (Nat.lt_succ_diag_r x)). Qed.
Lemma even : lin3xw4_even.evenRow d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A6 & A7 & A8 & A9 & (Ev & _) & Ea). pose proof (lin3xw4_even.ap_pos _ (proj1 A1)) as Ap. do 6 (split;[assumption|]). split;[lia|]. split;[|exact (conj Ev Ea)]. assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;lia). lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof. exact (lin3xw4_even.forms d r x i even). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma adic : lin3xz3_num.adicAt P f y. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Ad) & _). exact Ad. Qed.
(* the sliver above AP is empty *)
Lemma over : (8*4^Z.of_nat P+11*Z.of_nat P+95<=y)%Z.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & A & _). pose proof forms as (Fa & _). pose proof (lin3xz3_num.sliver_empty P f y adic) as N. lia. Qed.
Lemma land : lin3xw4_visit.landing P y.
Proof. pose proof H as (RA & _ & _ & _ & _ & _ & _ & A & _). pose proof forms as (_ & _ & S0). exact (lin3xw4_row.landing_of P y (proj1 RA) over ltac:(lia)). Qed.
Lemma half_f : 2*f<=P /\ 128<=f.
Proof. destruct (proj1 adic) as (_ & Fl1 & Fl2 & _). pose proof (Nat.div_mod_eq P 2). lia. Qed.
Lemma high_slot : exists a b G,lin3xu2_core.highSlot P y a b G.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & _) & _). pose proof half_f. exact (lin3xw4_even.high_slot d r x i even ltac:(lia) land). Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
Definition feeOK (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(scale P*scale P)<=Z.of_N g)%Z /\ rN g=3
 | Some gf => (exists b0 c0,g=lin3e271_full.train_cost P b0 c0 /\ lin3e722_price.earlyPrice P b0 /\ lin3e722_price.earlyPrice P c0) /\ rN g=1 /\ (scale P<=Z.of_N g)%Z /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Theorem slot_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g /\ feeOK g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof. exact (lin3xw4_even.slot_fee d r x i even). Qed.
Local Notation slotB back := (lin3xw4_visit.deepSlot back d y (lin3e729_caller.returnFields d r x)).
(* ---- up to 512 X = 15 A : a strip *)
Lemma strip_at : (15*chargeAt P y<=512*scale P)%Z -> S (pick P y (P-f-1))+f<=P /\ lin3xu2_core.onStrip P (S (pick P y (P-f-1))) y.
Proof. exact (strip_of P f y (proj1 (proj1 H)) adic over). Qed.
Lemma strip_fee n : S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> exists js g b,lin3e729_caller.returnFields d r x=(js,lin3e525_tick.sixGap P,Some g,b) /\ lin3xw4_read.deepRead P n y g b /\ lin3xw4_read.frontD b=lin3xw4_link.deepFront x.
Proof.
 intros Nf On. destruct slot_fee as (js & g & b & F & _ & (Gu & Fe) & Em). pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _). pose proof RA as (Rg & Ch & _). pose proof (proj1 (proj2 Pl)) as D4. assert (J:dh d+S n<P) by lia.
 exists js,g,b. split;[exact F|]. split;[|unfold lin3xw4_link.deepFront;rewrite <-Em;destruct b;reflexivity]. split;[exact Gu|]. destruct b as [gf|].
 - destruct Fe as ((b0 & c0 & Eg & Eb & Ec) & _ & _ & Pb & Rb). split;[rewrite Eg;exact (lin3xz3_deep.room_zero P f (dh d) n y Rg Ch D4 row_mod H2 J Nf (proj1 adic) W high_slot On b0 c0 RA Eb Ec)|exact (conj Pb Rb)].
 - destruct Fe as (Fl & Fr3). exact (lin3xz3_deep.room_two P f (dh d) n y Rg Ch D4 row_mod H2 J Nf (proj1 adic) W high_slot On g Fl Gu Fr3).
Qed.
Lemma strip_reads n x0 mg : x0<=1 -> S n+f<=P -> lin3xu2_core.onStrip P (S n) y -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg (lin3xw4_link.deepFront x) (slotB (fun P=>lin3xu2_row.highBack P n)).
Proof.
 intros X01 Nf On R0 R1. destruct (strip_fee n Nf On) as (js & g & b & F & Dr & Ff). pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
 apply (lin3xv7_root.read_bound _ _ _ _ b X01).
 exact (lin3xz3_deep.deep_slot P f (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) row_mod H2 ltac:(lia) Nf (proj1 adic) W high_slot On x0 mg g b X01 R0 R1 Dr).
Qed.
(* ---- above it : the whole train, after P - f drops *)
Lemma price_nine : (0<=y<=9*scale P)%Z.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & A & _). pose proof forms as (_ & _ & S0). pose proof over as Ov. change (4^Z.of_nat P)%Z with (scale P) in *. lia. Qed.
Lemma fam_at : lin3xu9_cast.fam lin3e774_land.good P (dh d) y.
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & W & _) & _). exact (lin3xu9_cast.fam_windowed P (dh d) y W). Qed.
Lemma falls : (512*scale P<15*chargeAt P y)%Z -> lin3xx3_deep.deepFall P f y.
Proof.
 pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & _) & _).
 exact (falls_of P f (dh d) y adic (proj1 RA) (proj1 (proj2 Pl)) H2 Hf fam_at high_slot price_nine).
Qed.
Lemma fall_nums : (512*scale P<15*chargeAt P y)%Z -> let '(ws,(q,n,T,v)):=lin3xu2_core.cascadeH P (P-f-1) y in
 length (lin3xu2_core.sixLabel P::ws)=P-f /\ f+1<=n<=P /\ q+n=P+f /\ Forall (fun m=>scale f+2<=m<=64*(scale P*scale P))%Z (ws++[v]) /\
 (scale f<= -T-8*Z.of_N (lin3b1_jump.LpN q)-6<=64*(scale P*scale P))%Z /\ ((-T-8*Z.of_N (lin3b1_jump.LpN q)-6) mod 4=2)%Z /\ lin3xu2_core.fellAll q T.
Proof.
 intro Hi. destruct high_slot as (a & b & G & Sl). destruct half_f as (F2 & F1). pose proof H as (RA & Pl & _ & _ & _ & _ & _ & _ & (_ & H2 & Hf & W & _) & _).
 exact (lin3xx3_deep.deep_numbers P f (dh d) y a b G (proj1 adic) (proj1 RA) (proj1 (proj2 Pl)) H2 ltac:(lia) fam_at Sl Hi price_nine (falls Hi)).
Qed.
Lemma train_fee : exists js g b,lin3e729_caller.returnFields d r x=(js,lin3e525_tick.sixGap P,Some g,b) /\ fitF P f g /\ lin3xv7_root.slotEnd P g b /\ match b with None => 2 | Some _ => 0 end=x mod 4.
Proof.
 destruct slot_fee as (js & g & b & F & _ & (Gu & Fe) & Em). exists js,g,b. split;[exact F|]. pose proof (lin3xx3_fit.floor_le P f (proj1 adic)) as Hh. rewrite (lin3xv7_root.p4_scale P) in Hh. pose proof (lin3e774_residue.scale_pos P) as X1. unfold lin3xx3_fit.fitF.
 destruct b as [gf|];[destruct Fe as (_ & Rm1 & A & Pb & Rb3)|destruct Fe as (A & Rs)];(split;[split;[clear - A Hh X1;nia|exact Gu]|]);(split;[|exact Em]);[exact (conj Rm1 (conj Pb Rb3))|exact Rs].
Qed.
Lemma train_reads x0 mg : x0<=1 -> (512*scale P<15*chargeAt P y)%Z -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg (lin3xw4_link.trainFront x) (slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1))).
Proof.
 intros X01 Hi R0 R1. destruct train_fee as (js & g & b & F & Fg & Se & Em). pose proof (fall_nums Hi) as Nm. pose proof (proj1 H) as RA.
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F. apply (lin3xu3_core.exact_read _ x0 (lin3xx3_fall.tailG x0 P b));[unfold lin3xx3_fall.tailG;destruct b;lia|]. intros q s Q1 Q2 Fr.
 destruct (lin3xx3_fall.fall_read x0 P f mg g b X01 (proj1 RA) (proj1 (proj2 RA)) (proj1 adic) R0 R1 Fg Se y Nm q s Q1 ltac:(lia) Fr) as (o & l & e & Run & Mg & D). exists o,l,e. split;[exact Run|]. split;[|exact D].
 unfold lin3xw4_link.trainFront. rewrite <-Em. destruct b;exact Mg.
Qed.
Lemma low_tape : lowSide P y=true -> forall R,bandSlot f d r x R=slotB (fun P0=>lin3xu2_row.highBack P0 (pick P y (P-f-1))) R.
Proof. intros Sd R. unfold bandSlot,lin3xw4_visit.deepSlot,bandBack. cbv zeta. rewrite Sd. reflexivity. Qed.
Lemma high_tape : lowSide P y=false -> forall R,bandSlot f d r x R=slotB (fun P0=>lin3xu2_row.leanBack P0 (P0-f-1)) R.
Proof. intros Sd R. unfold bandSlot,lin3xw4_visit.deepSlot,bandBack. cbv zeta. rewrite Sd. reflexivity. Qed.

Theorem band_reads x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg (bandFront P y x) (bandSlot f d r x).
Proof.
 intros X01 R0 R1. unfold bandFront. destruct (lowSide P y) eqn:Sd;pose proof Sd as Sd';unfold lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (strip_at Sd') as (Nf & On). exact (lin3xu3_core.read_as _ _ _ _ _ _ _ _ _ (low_tape Sd) (strip_reads _ x0 mg X01 Nf On R0 R1)).
 - apply Z.leb_gt in Sd'. exact (lin3xu3_core.read_as _ _ _ _ _ _ _ _ _ (high_tape Sd) (train_reads x0 mg X01 Sd' R0 R1)).
Qed.
Theorem band_fee : exists j g b,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g.
Proof. destruct slot_fee as (j & g & b & A & B & _). exists j,g,b. exact (conj A B). Qed.
Theorem band_turn : lin3xw4_visit.deepWalk d r x (bandBack f).
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _ & _ & _ & (_ & H2 & Hf & W & _) & _). destruct (ready (S x) ltac:(lia)) as (V & L & Rp & Du & Li & Mk). destruct half_f as (F2 & F1).
 intros g R Fee. unfold bandBack. destruct (lowSide P (lin3e573_order.valueAt d r x (x/2))) eqn:Sd;pose proof Sd as Sd';unfold lowSide in Sd'.
 - apply Z.leb_le in Sd'. destruct (strip_at Sd') as (Nf & On).
   exact (lin3xw4_visit.strip_walk d r x V Rp Du Li Mk old_intact ltac:(lia) ltac:(lia) land H2 (pick P y (P-f-1)) ltac:(lia) W On g R Fee).
 - apply Z.leb_gt in Sd'. pose proof (fall_nums Sd') as Nm.
   refine (lin3xw4_visit.train_walk d r x V Rp Du Li Mk old_intact ltac:(lia) ltac:(lia) land H2 (P-f-1) ltac:(lia) W Sd' _ g R Fee).
   change (lin3e573_order.valueAt d r x (x/2)) with y. destruct (lin3xu2_core.cascadeH P (P-f-1) y) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
Qed.
End Band.
