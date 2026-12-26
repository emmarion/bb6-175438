From L3 Require lin3e221_loop lin3e224_class lin3e262_seed lin3e283_scheme lin3e312_block lin3e368_opening lin3e368_origin lin3e372_entry lin3e374_dates lin3e388_link lin3e389_date lin3e38_k2 lin3e390_guard lin3e391_top lin3e411_clock lin3e416_bits lin3e416_link lin3e417_col lin3e417_pass lin3e417_root.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e391_top lin3e416_bits lin3e416_link lin3e283_scheme lin3e224_class lin3e38_k2 lin3e221_loop lin3e417_pass lin3e417_col lin3e417_root lin3e368_origin lin3e374_dates lin3e389_date lin3e411_clock lin3e372_entry lin3e368_opening lin3e388_link lin3e390_guard lin3e312_block lin3e262_seed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma initial_level n : initialTests n -> level n<=107.
Proof.
 intros ((E & _) & _).
 unfold largeExp,atIndex,atWait,origin in E. destruct (branch n);lia.
Qed.
Local Opaque top_input lin3e27_geo.vL rows_at scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt.
Theorem dated_digits m n irr l R top src :
 let ka:=level n in let D:=highTable ka in let Q:=start3 m in
 let r:=remB ka irr 8 Q in let u:=top_input 2 D highMode Q r in
 initialTests n -> DatedBoth n irr l R (threeD ka 3) 8 highMode Q top src ->
 (2^marker_bits ka (2*m)|weight (highD ka) u)%Z.
Proof.
 intros ka D Q r u Tests (X & U).
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka r in X,U.
 set (ss:=rows_at (threeD ka 3) highMode Q r top) in *.
 destruct ss as [|s t];[exact (False_rect _ (proj1 (proj2 U)))|].
 refine (top_bits 2 D highMode Q r s t top 16 (marker_bits ka (2*m))
   (sizes_ok ka 3 3 K) (hres2_K ka K) (proj1 U) (proj2 (proj1 (proj2 U))) X
   (sync_zero _ _ _ _ (phase3 m)) (multiplier_cost 0) _ _).
 - unfold marker_bits. lia.
 - exact (root_digits ka (indexB irr 8 Q) (waitB irr 8 Q) (cost3 ka m)
     K (budget_bits ka m irr (initial_level n Tests))).
Qed.
