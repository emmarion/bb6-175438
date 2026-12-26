(* lin3ya6_bare (stage lin3ya6): ROW TWO UNPAID AT 0 mod 4 (Carry, one bare gap over row three) AS A ROWS PART, and its products with the two roots that
   could not take it before: the missing root at an even date (lin3xt2 OWED item 3) and the occupied root at C = 1 mod 4 (coupling K5 of lin3xu0).
   Before, a root law was stated from lin3e786_fields.atRoot (an ordinary row two); lin3xu0's product_rows therefore asked of the occupied root at C=1 that row two be not Carry.
   Here the root law is from lin3xi2_seed.atRootB (lin3ya6_parts.RootLawB) and the rows part ends there (lin3ya8_z_xu0_arr.entry_bare), so nothing couples them. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_parts lin3ya8_z_xu0_arr lin3xu0_state lin3xu0_arrive lin3ya0_width lin3ya8_z_xt2_prod lin3ya3_z_xs4_stop lin3ya3_z_xs4_product lin3xt2_prod lin3xt2_even lin3xt2_root lin3xs4_roots lin3w43_root lin3i22_rear lin3v05_end lin3f27_link.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e699_guard.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Section Bare.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypotheses (Kz:k=z+7) (Z1:1<=z).
Local Notation bareRows U2 U3 us := (lin3xu0_state.rowsV k 0 false ((U2,lin3xu0_state.Carry)::(U3,lin3xu0_state.Paid)::us)).
Theorem bare_entry U2 U3 us : length us=S z -> List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us=true ->
 lin3xu0_state.Facts k 0 ((U2,lin3xu0_state.Carry)::(U3,lin3xu0_state.Paid)::us) -> lin3ya6_parts.EntryB n0 z (bareRows U2 U3 us).
Proof. intros Ln Q F. exact (lin3ya8_z_xu0_arr.entry_bare n0 z Kz Z1 ltac:(lia) U2 U3 us Ln Q F). Qed.
Theorem even_bare mm U2 U3 us : lin3ya3_z_xs4_stop.StopOK n z mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xt2_even.evenR k) ->
 rootDate k mod 2=0 -> lin3xt2_root.missE k ->
 length us=S z -> List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us=true -> lin3xu0_state.Facts k 0 ((U2,lin3xu0_state.Carry)::(U3,lin3xu0_state.Paid)::us) ->
 lin3ya3_z_xs4_product.RowsOK n0 z (lin3xt2_prod.gF (lin3xt2_even.evenR k)) (bareRows U2 U3 us) ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros St W Ev Pr Ln Q F Rw. apply (lin3ya6_parts.product_B n0 z mm _ (bareRows U2 U3 us) Kz St W);[|exact (bare_entry U2 U3 us Ln Q F)|exact Rw].
 exact (lin3ya6_parts.even_B n0 ltac:(lia) Ev Pr).
Qed.
Theorem occ_one_bare mm U2 U3 us : lin3ya3_z_xs4_stop.StopOK n z mm ->
 lin3ya8_z_xt2_prod.WalkG n0 mm (lin3ya8_z_xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)) ->
 rootDate k mod 4=1 -> lin3w43_root.highPrice k (rootDate k) ->
 length us=S z -> List.forallb (fun p=>lin3xu0_arrive.quiet (snd p)) us=true -> lin3xu0_state.Facts k 0 ((U2,lin3xu0_state.Carry)::(U3,lin3xu0_state.Paid)::us) ->
 lin3ya3_z_xs4_product.RowsOK n0 z lin3f27_link.F1 (bareRows U2 U3 us) ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros St W M Pr Ln Q F Rw. apply (lin3ya6_parts.product_B n0 z mm _ (bareRows U2 U3 us) Kz St W);[|exact (bare_entry U2 U3 us Ln Q F)|exact Rw].
 exact (lin3ya6_parts.occ_one_B n0 ltac:(lia) M Pr).
Qed.
End Bare.
