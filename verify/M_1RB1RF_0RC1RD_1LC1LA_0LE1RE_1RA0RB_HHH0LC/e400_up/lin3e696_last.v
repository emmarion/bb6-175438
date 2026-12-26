From L3 Require lin3e227_upper lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e573_order lin3e653_find lin3e669_align lin3e669_first lin3e669_origin lin3e695_law lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e573_order lin3e653_find lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e695_law lin3e669_align lin3e669_first.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker capital lin3e570_row.rowPrice valueAt.
Definition rootFull k C :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 (tollL (dP d)<=valueAt d r C (markerAt 2 C))%Z.
Lemma full_last k C :
 7<=k -> rootFull k C -> rootFirst k C \/
 (rootPays k C /\ rootLen k C=markerAt 2 C).
Proof.
 intros K X.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0).
 set (m:=markerAt 2 C). set (h:=rootLen k C).
 change (tollL (dP d)<=valueAt d r C m)%Z in X.
 destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) m)
   as [J [E _]].
 change (h<=m) in J.
 change (h=m \/ (valueAt d r C h<=?AP (dP d))%Z=false) in E.
 destruct E as [E|E].
 - right. split;[unfold rootPays;fold d r h;rewrite E;exact X|exact E].
 - apply Z.leb_gt in E. destruct (Nat.eq_dec h m) as [A|A].
   + right. split;[unfold rootPays;fold d r h;rewrite A;exact X|exact A].
   + left. destruct (Nat.eq_dec (C mod 2) 0) as [Y|Y].
     * left. assert (B:m=C/2).
       { unfold m,markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
         pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
       rewrite B in X. exact X.
     * right. split;[pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia|].
       pose proof (proj1 (bottom_ready k K)) as V.
       pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.Div0.mul_div_le (C+1) 2).
       pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
       pose proof (Nat.Div0.mul_div_le C 2). unfold m,markerAt in J,A.
       exact (Z.lt_le_trans _ _ _ E (mark_order d r C h C (C/2) (proj1 V)
          (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia))).
Qed.
