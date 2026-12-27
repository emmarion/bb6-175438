From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e30_to_e40_chk e343_to_e695_law e39_to_w08_pow
 e437_to_e566_core e448_to_f23_slots e491_to_e706_join e516_to_e715_compare e522_to_e566_weight e648_to_x93_return e652_to_i37_row e678_to_e716_rear
 e714_to_x04_gap e725_space_to_space e734_to_x03_tape e774_to_xf2_cut f17_to_h93_rows f56_to_xe5_cut h20_to_h30_restart h32_to_x21_row
 h68_to_x12_v_i40_rows.
From L3 Require lin3e318_three.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_unit lin3e41_tow lin3e27_geo.
Import lin3e9_unit lin3f10_guard lin3e41_tow lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e38_lvl lin3i40_toll.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lin3h22_values.amountAt lamT Z.pow.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Lemma front_none d r u m h f : (u<m)%nat -> rowFrontG d r u m (cutFields d r h 0) f=(FE,3%nat).
Proof. intro H. unfold lin3i42_link.rowFrontG. destruct (m-u)%nat eqn:E;[exfalso;lia|]. rewrite lin3i41_prices.fields_none. reflexivity. Qed.
Lemma front_pair d r u m h f : (u<m)%nat -> 2<=dlam d -> rowFrontG d r u m (cutFields d r h 3) f=(F1,3%nat).
Proof. intros H L. unfold lin3i42_link.rowFrontG. rewrite (lin3i43_slots.fields_pair d r h L). reflexivity. Qed.
From L3 Require Import lin3e41_tow.
Import lin3e39_inst lin3e20_zone lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Section Tie.
Variables (d:ldat) (W:Z) (x:nat->Z) (U K:nat).
Hypothesis R : lin3x17_row.rowRect d W x U K.
Lemma p128 : (128<=dP d)%nat.
Proof. pose proof (proj1 (proj1 (proj1 (proj2 R)))) as S9. clear - S9. lia. Qed.
End Tie.
