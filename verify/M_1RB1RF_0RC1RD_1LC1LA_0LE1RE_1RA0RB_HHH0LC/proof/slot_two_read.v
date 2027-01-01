(* The turn of an unpaid visit at any price with settled last digits, and the rest of the fee behind the word that it leaves. *)
From L3 Require size_costs row_ascent rung_wake.
From L3 Require price_charge_at strip_head strip_search rung_need.
From L3 Require Import visit_step slot_unit row_visit child_enter strip_drop strip_row stop_opening strip_visit slot_clear.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
Import row_visit register_state rung_need.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
(* What is left of the train cost g of two prices b and c with the same digits, behind the word of a price y on strip 0: five times 3*rest+(W-27 P-42) is
   a multiple of 4^(f+5). So it pays, or the word stands on a rung. Both heads ask the same; only the top rung and the need differ. *)
Theorem clear_fee P f W y b c q n T : let p:=(2*P+2)%nat in let g:=row_ascent.train_cost P b c in let E:=strip_search.shortE n T in let rest:=Z.of_N g-4-strip_search.shortCost q n T in
 size_row.size_row.RegA P -> slot_clear_numbers.floorOK P f -> slot_clear_numbers.digits P f W b -> slot_clear_numbers.digits P f W c -> 0<=b -> 0<=c ->
 (q+n=2*P)%nat -> 15*E=32*(p4 P*(8*p4 P-15*strip_search.lowStart P y))-76 -> E<=256*(p4 P*p4 P) -> 0<=E -> Z.of_N g<=64*p4 (Pnx P) ->
 0<rest /\ forall side,strip_visit.room_side side P p (Z.to_N rest) (register_residue.rN g) \/ strip_visit.rungB side P (Z.to_N rest).
Proof.
 intros p g E rest RA Fo (Db & (w & D3) & (W1 & W2)) (Dc & _) B0 C0 Q Ev E2 E0 Up. destruct Fo as ((F1 & F2 & Fh) & Sq). pose proof (proj1 RA) as Rg.
 pose proof (merge_fee.fee_closed P b c Rg) as Fe. cbv zeta in Fe. rewrite <-(merge_fee.train_price P b c Rg B0 C0) in Fe. fold g in Fe.
 pose proof (strip_table.short_cost_form P q n T (proj1 (proj2 RA)) Q) as Co. fold E in Co. pose proof (size_costs.A_big P Rg) as Big.
 assert (Xb:0<=p4 P*b) by (apply Z.mul_nonneg_nonneg;lia). assert (Xx:1000*p4 P<=p4 P*p4 P) by (apply Z.mul_le_mono_nonneg_r;lia). assert (Xn:0<=Z.of_nat P*p4 P) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Pos:0<rest) by (unfold rest;lia). split;[exact Pos|]. intro side.
 set (h:=(f+5)%nat) in *. set (k:=topB side p). assert (Hh:p4 h=1024*p4 f) by (unfold h;rewrite register_size.p4plus;change (p4 5) with 1024;ring).
 assert (N:(2*P+1<=k<=2*P+2)%nat) by (unfold k,p,topB;destruct side;lia).
 assert (P2:512*Z.of_nat P<=Z.of_nat P*Z.of_nat P) by (clear - F1;nia). pose proof (strip_gap.need_at P side (proj1 (proj2 RA))) as Ne. fold p k in Ne.
 assert (Dg:(p4 h | 3*rest+(W-27*Z.of_nat P-42))).
 { apply (Znumtheory.Gauss _ 5).
   - replace (5*(3*rest+(W-27*Z.of_nat P-42))) with (p4 P*(15*(1024*p4 P-128*(y-b)-32))+(15*b+W)+4*(15*c+W))
      by (unfold rest;rewrite Co;unfold strip_search.lowStart,price_charge_at.chargeAt in Ev;lia).
     apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_mul_l,(register_size.p4_div h P);pose proof (Nat.div_mod_eq P 2);unfold h;lia|exact Db]|apply Z.divide_mul_r;exact Dc].
   - rewrite !p4_eq,token_tests.pow4_2 by lia. apply Znumtheory.rel_prime_sym,Zpow_facts.rel_prime_Zpower_r;[lia|]. apply Znumtheory.Zgcd_1_rel_prime. reflexivity. }
 pose proof (strip_merge.even_mod n T) as E4. fold E in E4.
 assert (Res:(rest-Z.of_N (needB side p)) mod 4=Z.of_N g mod 4) by (rewrite Ne;unfold rest;rewrite Co;clear - E4;lia).
 unfold strip_visit.room_side,margin_range.ranged,strip_visit.rungB,holdsB,rung_wake.onRung,rung_wake.bandR. fold p k. set (need:=needB side p) in *.
 destruct (slot_rest.rest_stands P k h (W-27*Z.of_nat P-42) rest _ ltac:(lia) ltac:(exists (w-15*Z.of_nat P-21);lia) Dg Pos eq_refl
   ltac:(clear - Sq F1 P2 W2 Hh;lia)) as [L|(u & U & En & Band)];rewrite <-Ne in *;[left|right].
 - assert (Le:rest<=Z.of_N g) by (unfold rest;clear - Co E0;lia). clear - L Res Pos Up Le. split;[lia|]. apply register_residue.rN_of. rewrite N2Z.inj_sub,Z2N.id by lia.
   rewrite Res. exact (proj1 (register_residue.rN_of g _) eq_refl).
 - pose proof (register_jump.LpN_eq u). clear - En Band H U Pos.
   assert (2<=u)%nat by (clear - En Band;destruct u as [|[|u]];[change (Z.of_N (register_jump.LpN 0)) with 1 in *|change (Z.of_N (register_jump.LpN 1)) with 5 in *|];lia).
   exists u. split;[lia|]. split;[split;lia|lia].
Qed.
Local Close Scope Z_scope.
(* The strip of a price past the first threshold. Its digits keep it off
   the last edge, so at most P-f markers drop before the word stops. *)
Local Notation charge := price_charge_at.chargeAt.
Import strip_table strip_drop.
Lemma strip_of P f y : slot_clear_numbers.adicAt P f y -> (352*p4 P<15*charge P y<=512*p4 P)%Z -> exists j,j+f<=P /\ onStrip P j y.
Proof.
 intros Ad [Lo Up]. destruct (proj1 Ad) as ((_ & _ & F2) & _).
 pose proof (slot_clear_numbers.below_empty P f y Ad) as N.
 destruct (strip_at P y (P-f) Lo) as (j & J & On).
 - pose proof (strip_search.raise_closed (S (P-f)) P ltac:(lia)) as C. replace (S P-S (P-f)) with f in C by lia. rewrite register_size.fourS in C.
   unfold strip_search.lowStart. lia.
 - exists j. split;[lia|exact On].
Qed.
(* The gap g of a slot at its price: it is wide, or it is the cost of a train at the two prices u and v before, with an older word b behind it. *)
Local Notation rN := register_residue.rN.
Definition slotFee P (u v:Z) (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => (446*(p4 P*p4 P)<=Z.of_N g)%Z
 | Some _ => g=row_ascent.train_cost P u v /\ (0<=u)%Z /\ (0<=v)%Z end.
Definition sameDigits P f u v := exists W,slot_clear_numbers.digits P f W u /\ slot_clear_numbers.digits P f W v.
(* What a fall on strip j leaves of the gap pays the short word: the child takes 256 X^2 on strip 0 and 64 X^2 later, the longest word 171 X^2, and a train cost is
   above 273 X^2. Only strip 0 in front of an older word can leave less; there the rest is known exactly, and by its last digits it pays or stands on a rung. *)
Theorem fee_ready P f h j y g w u v ws n T last :
 size_row.size_row.RegA P -> slot_clear_numbers.floorOK P f -> h+j<P -> onStrip P j y -> slotFee P u v g w -> (w<>None -> sameDigits P f u v) ->
 fell P h j y ws n T last ->
 let q:=fallSize P j n in let rest:=Z.to_N (Z.of_N g-4-strip_search.shortCost q n T) in
 (4+strip_search.shortCost q n T<=Z.of_N g)%Z /\ forall side,strip_visit.room_side side P (q+n+2) rest (rN g) \/ j=0 /\ w<>None /\ strip_visit.rungB side P rest.
Proof.
 intros RA Fo J On (Gu & Ok) Clear Fell q rest. pose proof (proj1 RA) as Rg. destruct (strip_visit_numbers.strip_value P h y j ws n T last Rg J On Fell) as (Ev & E1 & E2 & E3).
 set (E:=strip_search.shortE n T) in *. pose proof Fell as (_ & (N & _) & _). assert (Q:q+n=2*P-j) by (unfold q;lia). clearbody q.
 pose proof (size_costs.A_big P Rg) as Big. assert (Xx:(1000*p4 P<=p4 P*p4 P)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Ln:(3*Z.of_N (register_jump.LpN (2*P+2))<=64*(p4 P*p4 P))%Z).
 { pose proof (register_size.LpN_Z (2*P+2)) as L. replace (S (2*P+2)) with (P+P+3) in L by lia. rewrite !register_size.p4plus in L. change (p4 3) with 64%Z in L. lia. }
 assert (Pays:(18+E+8*Z.of_N (register_jump.LpN (2*P+2))<=Z.of_N g)%Z -> (4+strip_search.shortCost q n T<=Z.of_N g)%Z /\
   forall side,strip_visit.room_side side P (q+n+2) rest (rN g) \/ j=0 /\ w<>None /\ strip_visit.rungB side P rest).
 { intro A. pose proof (fun side=>slot_fit.paid_side side P q n T g ltac:(lia) ltac:(fold E;lia) Gu A) as R. split;[|intro side;left;exact (R side)].
   destruct (R false) as ((Lo & _) & _). lia. }
 destruct w as [gf|];[|apply Pays;lia]. destruct Ok as (-> & U0 & V0). destruct (Clear ltac:(discriminate)) as (W & Du & Dv). destruct j as [|i].
 - cbn [strip_search.raise] in Ev. rewrite Z.add_0_r in Ev. rewrite Nat.sub_0_r in Q.
   destruct (clear_fee P f W y u v q n T RA Fo Du Dv U0 V0 Q Ev E2 ltac:(fold E;lia) Gu) as (Pos & Ready). rewrite Q. split;[lia|].
   intro side. destruct (Ready side) as [R|R];[left;exact R|right]. split;[reflexivity|]. split;[discriminate|exact R].
 - apply Pays. specialize (E3 ltac:(lia)). pose proof (merge_fee.fee_closed P u v Rg) as Fe. cbv zeta in Fe. rewrite <-(merge_fee.train_price P u v Rg U0 V0) in Fe.
   pose proof (Z.mul_nonneg_nonneg (p4 P) u ltac:(lia) U0). pose proof (Z.mul_nonneg_nonneg (Z.of_nat P) (p4 P) ltac:(lia) ltac:(lia)). lia.
Qed.
Import slot_two_words.
(* The turn of an unpaid visit, for a row and for a block: any price between 352 X and 9 X, charge and price, with settled last digits falls into the
   gap of the slot. Up to 15 A=512 X the fall ends on a strip; beyond, the register loses P - f sizes and dies between the markers of
   the train: its own train and the rest of the old one stay behind. *)
Theorem unpaid_visit P f y g b u v : size_row.size_row.RegA P -> slot_clear_numbers.adicAt P f y -> (y mod 2=1)%Z ->
 (352*p4 P<15*charge P y)%Z -> (y<=9*p4 P)%Z -> slotFee P u v g b -> (6<=Z.of_N g)%Z -> oldAt P (rN g) b ->
 (b<>None -> sameDigits P f u v) ->
 strip_scan.stops P y (visit_step.sixGap P,Some g,b).
Proof.
 intros RA Ad Odd Lo Y9 Ok G6 Old Clear. pose proof (proj1 Ad) as Fo. pose proof (proj1 RA) as Rg.
 pose proof (slot_clear_numbers.seed_digits P f y Ad Rg Odd) as W. set (h:=f-1) in *. assert (Hf:h<f) by (unfold h;destruct Fo as ((_ & F6 & _) & _);lia).
 assert (F2:2*f<=P) by (destruct Fo as ((_ & _ & Fl) & _);lia).
 (* X is about AP/8, so 15 A is about 480 X at AP. *)
 assert (Num:(6<=y)%Z /\ (15*charge P y<=472*p4 P -> y<=price_register.AP P)%Z /\ (y<=price_register.AP P -> 15*charge P y<=512*p4 P)%Z).
 { pose proof (row_tenth.ap_form P Rg) as Af. pose proof (size_costs.A_big P Rg) as BA. clear - Lo Af BA. unfold price_charge_at.chargeAt in *. lia. }
 destruct Num as (Y6 & Near & Strips). pose proof (proj1 W) as H3.
 destruct (strip_scan.contact_at P h y Rg Odd W (conj Y6 Y9)) as (far & At & Side).
 destruct (Z_le_gt_dec (15*charge P y) (512*p4 P)) as [Up|Hi].
 - destruct (strip_of P f y Ad (conj Lo Up)) as (j & J2 & On). assert (J:h+j<P) by (clear - J2 Hf;lia).
   assert (J1:far=true -> 1<=j) by (intros ->;destruct j;[apply strip_table.strip_zero in On;specialize (Near On);clear - Side Near;lia|clear;lia]).
   destruct (strip_row.fall far P h y j At Y9 J1 J W (proj1 On)) as (ws & n & T & last & Fell & Run).
   destruct (fee_ready P f h j y g b u v ws n T last RA Fo J On Ok Clear Fell) as (Fee & Ready).
   exact (strip_scan.strip_stops P h j y ws n T last g b RA J W On Fell Run Old Fee Ready).
 - apply Z.gt_lt in Hi. destruct far;[|specialize (Strips Side);clear - Strips Hi;lia]. assert (J:h+(P-f)<P /\ 1<=P-f) by (clear - H3 Hf F2;lia). destruct J as (J & J1).
   destruct (strip_row.fall true P h y (P-f) At Y9 (fun _=>J1) J W (beyond_strip P (P-f) y (Nat.le_sub_l P f) Hi)) as (ws & n & T & last & Fell & Run).
   exact (strip_slot.train_stops P f h y ws n T last g b Ad Rg Y9 Fell Run (conj G6 (proj1 Ok)) Old).
Qed.
