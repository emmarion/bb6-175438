From L3 Require lin3e11_inv lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e38_lvl lin3e41_tow lin3e504_hist lin3e504_update lin3e530_ledger lin3e546_gate lin3e548_cut lin3e573_order lin3e594_prefix lin3e669_origin lin3e671_law lin3e715_saved lin3e717_cap lin3e717_digits lin3e718_paid lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e671_law lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e594_prefix lin3e259_index lin3e546_gate lin3e548_cut lin3e504_update lin3e718_paid.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e530_ledger lin3e11_inv lin3e717_cap lin3e717_digits.
Local Open Scope nat_scope.
Lemma last_valid k C :
 let d:=lowD k 3 in let r:=due k 0 in let v:=C-1 in
 7<=k -> lin3e548_cut.firstOver k C -> 1<=C ->
 (valueAt d r v (markerAt 2 v)<=dM d)%Z.
Proof.
 intros d r v K F H.
 assert (J:markerAt 2 v<=v) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (v+1) 2);lia).
 unfold d,r. rewrite bottom_price by lia. unfold mark. rewrite written_value by lia.
 exact (proj1 (limit_iff k v ltac:(lia)) (proj1 F v ltac:(unfold v;lia))).
Qed.
Theorem initial_marks k :
 let C:=rootDate k in 7<=k -> validMarks k C (markerAt 2 C).
Proof.
 intros C K. set (v:=C-1). set (d:=lowD k 3). set (r:=due k 0).
 pose proof (proj1 (room_digits k C 0 K (le_n _) (Nat.le_0_l _))) as Age.
 unfold clearanceExp in Age.
 pose proof (last_valid k C K (root_date k K) ltac:(lia)) as T. fold d r v in T.
 destruct (bottom_ready k K) as [[D [_ [B _]]] A].
 unfold validMarks,passGaps,gapsOf,saved,ledger,tagged. fold d r v.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (M:i<=markerAt 2 v /\ markerAt 2 v<v).
 { unfold v,markerAt in *. pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.Div0.mul_div_le (C+1) 2).
   replace (C-1+1) with C by lia. lia. }
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r v i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - split;[exact (floor_root k v i K ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r v i v (markerAt 2 v) D B ltac:(lia) ltac:(lia)
     (le_n _) (proj1 M)) (Z.le_trans _ _ _ T (proj1 (proj2 (proj2 (proj2 A)))))).
 - exact (marker_digit k v i K ltac:(lia)).
Qed.
