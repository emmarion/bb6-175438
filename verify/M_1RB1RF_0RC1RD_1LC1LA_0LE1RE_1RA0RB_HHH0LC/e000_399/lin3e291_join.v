From L3 Require lin3e236_fresh lin3e243_place lin3e252_class lin3e252_link lin3e253_transfer lin3e254_cap lin3e259_origin lin3e262_exact lin3e262_seed lin3e38_up lin3e39_inst lin3e41_cyc lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e41_cyc.
Import ListNotations.
From L3 Require Import lin3e259_origin lin3e236_fresh lin3e39_inst lin3e262_seed lin3e262_exact lin3e254_cap lin3e253_transfer lin3e252_class lin3e252_link lin3e243_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi lin3e39_link.kapN lin3e27_geo.lamNext lin3e39_link.phiG lin3e39_link.EXG lin3e27_geo.vL.
Lemma fresh_equation d x G v :
 (15*Z.of_N G+linkPhi d x)/15=v ->
 15*v=15*Z.of_N G+linkPhi d x.
Proof.
 intros <-. symmetry. apply Z.div_exact;[lia|exact (link_exact d x G)].
Qed.
Lemma fresh_middle ka w xs y v st :
 xs<>[] -> pre3 ka (freshL xs y) -> syncedAt ka xs y v ->
 allows4 ka v -> aligned4 ka v st ->
 TInv [middle ka w;highD ka] [freshL xs y;st].
Proof.
 intros Ne P (H & E) ((_ & _ & V) & _) (U & C & B & F).
 split;[exact P|]. split;[|exact (conj U (conj I I))].
 rewrite lam4_eq,kap4_eq,kapLv_unf in F,V.
 exists v. split.
 2:{ destruct (rsOf st);[exact I|exact F]. }
 refine (linkD_0 _ _ _ _ _ _ _ _ _ _ _ _ _ P Ne _).
 replace (Z.of_nat (y-2)) with (Z.of_N (N.of_nat (y-2))) in H,E by lia.
 split;[exact H|]. split.
 - exact (fresh_equation (middle ka w) (last xs 0) (N.of_nat (y-2)) v E).
 - exact (conj C (conj B V)).
Qed.
