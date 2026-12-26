From L3 Require lin3e15_cross lin3e15_ucls lin3e267_class lin3e267_law lin3e267_small lin3e270_complete lin3e270_range lin3e27_geo lin3e305_room lin3e316_wide lin3e318_ratio lin3e318_three lin3e38_lvl lin3e38_sz lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e42_fast lin3e573_order lin3e581_range lin3e584_row lin3e591_land lin3e645_wide lin3e656_cost lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_law lin3e38_lvl lin3e39_inst lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3e581_range lin3e15_cross lin3e15_ucls lin3e591_land lin3e27_geo lin3e645_wide.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
From L3 Require Import lin3e267_class lin3e267_small lin3e270_complete lin3e270_range lin3e40_x lin3e40_w4 lin3e41_fin lin3e316_wide lin3e318_three lin3e318_ratio lin3e305_room lin3e656_cost lin3e42_fast lin3e38_sz.
Local Open Scope nat_scope.
Local Opaque lamT kapT PL AP WokG lin3e9_inv.mZ.
Definition extendible d r u :=
 next_cost (dcl d) /\ rapid d /\
 forall i,i<=u/2 -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Lemma quick_scale i : (16<=lamT (S i))%Z.
Proof.
 rewrite lamT_S. unfold lamNext. rewrite Z.pow_2_r. pose proof (lamT_ge i).
 set (q:=(lamT i*muL (lamT i))%Z).
 assert (T:(10<=q)%Z) by (unfold q,muL;nia). nia.
Qed.
Lemma broad_profile k z :
 7<=k -> z<=k -> next_cost (dcl (profile k z)) /\ rapid (profile k z) /\ wide (profile k z).
Proof.
 intros K Z0. set (i:=rowIndex z). set (P:=PL k (S (S i))).
 assert (R:RegSz P) by exact (proj1 (regA_PL k _ ltac:(lia))).
 split;[destruct z;[exact cf_cost|exact cb_cost]|]. split.
 - exact (conj (quick_scale i) (conj (kap_all k (S i) ltac:(lia)) (toll_ratio P R))).
 - split;[exact R|]. split;[reflexivity|]. split;[exact (proj2 (profile_class z))|].
   change (WokG (AP P) (rowClass z) P (span k i) (residue k (span k i) i)=true).
   destruct (all_width k z K Z0) as [U V]. unfold childH in U,V. fold i in U,V. unfold P.
   rewrite (small_landing k (span k i) i (rowClass z) ltac:(lia) ltac:(lia) ltac:(lia)).
   unfold i. destruct z as [|z].
   + change (WokG (target k 2) ucf3A (PL k 4) (span k 2) 3=true).
     replace (span k 2) with (k+11) by (unfold span;lia). exact (proj1 (windows5 k ltac:(lia))).
   + exact (proj1 (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia))).
Qed.
