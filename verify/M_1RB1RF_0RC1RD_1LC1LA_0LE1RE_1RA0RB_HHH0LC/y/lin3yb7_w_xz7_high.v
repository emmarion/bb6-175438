(* lin3yb7_w_xz7_high (stage lin3xz7): THE LINE'S ROW LAW FOR A MISSED ROW FROM 8.67 X TO ITS TOLL, over lin3yb7_w_yb1_kindA.
   topAt k m   : 49 <= lU k m (k-5), the date of the top row; true at m = rootM k, k >= 9 (top_root).  It stands in for 8 k + 400 <= h, which is NOT used.
   farRow k m i: one visit more fits: the date is two or more below the deadline, three or more for row two.
   row_kind    : from rowFacts to lin3yb7_w_xz7_kind: any kind of missed row gives its law, whatever the flag b: marker 0 at the deadline may be saved or SPENT, so no goneAt is asked.
   high_law    : row_miss, 867 X <= 100 price, any parity -> rowLaw n m b false i, both b.   No level theorem, no cap, no width. *)
From L3 Require lin3yb7_w_xz7_kind lin3yb7_w_yb1_kindA lin3yb1_kind lin3yb1_date lin3yb1_own lin3yb1_rect lin3yb7_w_xy2_lean lin3xy9_top lin3xy9_clock lin3yb7_w_xz5_price lin3xy2_tape lin3yb7_w_xy2_rows lin3e565_seed lin3e565_tail lin3e570_row lin3e573_order lin3e9_unit lin3exv_edge lin3e729_caller lin3f27_link lin3e227_upper.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3e41_tow lin3b2_rle.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Definition topAt (k m:nat) : Prop := 49<=lU k m (k-5).
Definition farRow (k m i:nat) : Prop := lU k m i+2<=lM k m i /\ (i=0 -> lU k m i+2<lM k m i).
Theorem top_root k : 9<=k -> topAt k (lin3yb1_own.rootM k).
Proof. intro K. destruct (lin3xy9_top.top_line k K) as (_ & _ & _ & _ & E & _). unfold topAt. rewrite E. apply le_n. Qed.
Lemma date_low k m i : i+5<=k -> topAt k m -> 13<=lU k m i.
Proof. intros I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F. pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate)). lia. Qed.
(* what a kind of missed row must say, in the row's own numbers *)
Definition kindFor (n m i:nat) : Prop := forall (d:ldat) (W:Z) (xs:nat->Z) (h q D pm:nat),
 let ka:=level n in let u:=thirdDate h+q in u=lU ka m i -> D=lM ka m i ->
 9<=ka<=ka -> i+5<=ka -> dlam d=lin3e39_inst.lamT (S i) -> dkap d=lin3e39_inst.kapT ka (S i) -> dP d=lin3e38_lvl.PL ka (S (S i)) ->
 lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d -> dh d<=4*ka+20 -> (4*dM d<=4^Z.of_nat (dP d))%Z -> q<=3 ->
 lin3xy9_clock.readyAt ka (S i) u -> lin3yb7_w_xz5_price.farAt ka i u -> 13<=u -> (valueAt d (xs 0%nat) (D-1) 0<=AP (dP d))%Z -> S u<pm -> pm<=D<=S pm -> dh d=dh (lin3xu0_row.rD ka i) -> dc d=dc (lin3xu0_row.rD ka i) ->
 rowPrice d (xs 0%nat) u=lP ka i (lU ka m i) -> dP d=lSz ka i ->
 exists o f,lin3yb7_w_xy2_lean.leanGives d xs h q D pm o f ((valueAt d (xs 0%nat) D 0<=AP (dP d))%Z \/ lin3exv_edge.spentMark d (xs 0%nat) D).
Theorem row_kind n m b i : i+5<=level n -> topAt (level n) m -> farRow (level n) m i -> kindFor n m i -> lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp (Fr & F0) Kd d W xs pm F. unfold kindFor in Kd. cbv zeta in Kd. set (ka:=level n) in *. set (u:=lU ka m i) in *. set (D:=lM ka m i) in *.
 unfold lin3yb7_w_yb1_kindA.rowFacts in F. cbv zeta in F. fold ka in F. fold u in F. fold D in F.
 destruct F as ((K & _) & (El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mny) & (Bw & Ma) & (U9 & _) & Zero & (Up & Pm) & _ & _ & (Fh & Fc) & Pd).
 destruct (lin3yb1_date.split_date u U9) as (Eu & Q). assert (Eu':thirdDate (thirdLength u)+lin3yb1_date.sl u=u) by (symmetry;exact Eu).
 assert (Upm:S u<pm) by (destruct i as [|j];[specialize (F0 eq_refl);lia|specialize (Pd ltac:(lia));lia]).
 assert (Pr:rowPrice d (xs 0) u=lP ka i u).
 { change (valueAt d (xs 0) u (u/2)=lP ka i u). exact (lin3yb1_rect.value_is ka i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 pose proof (Kd d W xs (thirdLength u) (lin3yb1_date.sl u) D pm) as G. rewrite Eu' in G.
 destruct (G eq_refl eq_refl K I5 El Ek Ep R Ra Li Co Dh Mny Q (lin3xy9_clock.line_ready ka m i ltac:(lia) I5 Tp) (lin3yb7_w_xz5_price.date_far ka m i ltac:(lia) I5 Tp) (date_low ka m i I5 Tp) Zero Upm Pm Fh Fc Pr Ep) as (o & f & Gv).
 destruct (Gv (lin3e729_caller.returnFields d (xs 0) u)) as (A & B & C & E). rewrite Eu' in A,B,C,E.
 exists u,(lin3e729_caller.returnFields d (xs 0) u),(Some o),(fun _:lin3f27_link.front=>f). split;[exact A|]. split;[exact B|]. split;[intros _;exact C|]. split;[intros _ Mk _;exact (E Mk)|]. split;[lia|discriminate].
Qed.
Theorem high_law n m b i : i+5<=level n -> topAt (level n) m -> farRow (level n) m i -> lin3yb1_kind.row_miss (level n) m i ->
 (867*4^Z.of_nat (lSz (level n) i)<=100*lP (level n) i (lU (level n) m i))%Z -> lin3yb7_w_yb1_kindA.rowLaw n m b false i.
Proof.
 intros I5 Tp Fr (_ & Lo & Un) Hi. apply row_kind;[exact I5|exact Tp|exact Fr|].
 intros d W xs h q D pm ka u _ _ K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm _ _ Pr Sz. subst ka. rewrite <-Pr,<-Sz in Lo,Un,Hi.
 do 2 eexists. exact (lin3yb7_w_xz7_kind.high_kind n i d W xs h q D pm K I El Ek Ep R Ra Li Co Dh Mny Q Rd Fa U13 Zero Upm Pm Lo Hi Un).
Qed.
