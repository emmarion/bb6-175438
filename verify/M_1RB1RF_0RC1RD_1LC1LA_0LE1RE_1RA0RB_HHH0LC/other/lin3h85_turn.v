From L3 Require lin3e267_law lin3e270_range lin3e27_geo lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w3 lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_line lin3e9_inv lin3h36_four.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Lemma lined_e4 k w : 7<=k -> lin3e695_drop.linedUp (e4 k w).
Proof.
 intro K.
 destruct (lin3e267_law.small_residue k (k+9) 1 ltac:(lia) (lin3e41_fin.Hj9 k ltac:(lia))
   ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [q E].
 refine (lin3e695_line.from_params _ (lin3e38_lvl.PL k 3) (k+9) _ _ _ _ ltac:(lia) _ _ _
   (lin3e695_line.room_at k (k+9) 1 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) E).
 - split;[exact (lin3e38_lvl.regPL k 3 ltac:(lia))|]. split;[reflexivity|].
   exact (conj (proj2 (lin3e40_x.clsX_D lin3e39_ncfz.ucb3 (or_introl eq_refl))) (lin3e40_w4.wokG4_K k ltac:(lia))).
 - reflexivity.
 - reflexivity.
 - exact (lin3e41_fin.c4h_eq k).
Qed.
Lemma compatible_e4 k w : 3<=k -> lin3e579_class.compatible (e4 k w).
Proof.
 intro K. split;[exact (lin3e579_speed.scale_even 2)|].
 change (dc (e4 k w)) with (lin3e40_w4.c4h k). change (dh (e4 k w)) with (k+9).
 split;[rewrite (lin3e41_fin.c4h_eq k);apply Z.mod_pos_bound,lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL.
 change (dlam (e4 k w)) with (lamT 2). change (dkap (e4 k w)) with (kapT k 2).
 rewrite Z.add_comm. exact (lin3e41_fin.hres4_T k K).
Qed.
