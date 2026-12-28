From L3 Require Import c7_to_e531_head d0_to_e18_cycle e221_to_e308_gate e237_to_xx0_contact e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e445_to_i49_final e494_to_h10_route e495_to_e498_short e772_bounds_to_bounds e774_to_e775_base
 e83_to_e105_model e9_to_e16_pi.
(* The price at marker (C+1)/2 of the root, for either initial mass.
   mark_gap counts the growth steps that determine its 2-adic residue. *)
From L3 Require lin3e27_geo.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require lin3e35_kap lin3e9_inv lin3b1_jump.
Import lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e41_tow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due LINE_ k 0).
Local Notation P k := (lin3e223_place.upperP k).
Definition lx (k C:nat) : Z := lin3e573_order.valueAt (d0 k) (r0 k) C (lin3e259_index.markerAt 2 C).
Lemma mark_le C : (1<=C)%nat -> (lin3e259_index.markerAt 2 C<=C)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
Theorem lx_res k C : (7<=k)%nat -> lin3h68_root.firstOverL LINE_ k C -> (1<=C)%nat -> lx k C mod lin3e9_inv.mZ (dh (d0 k))=dc (d0 k).
Proof.
 intros K F C1. pose proof (lin3h70_root.bottom_ageL LINE_ k C ltac:(clear - K;lia) F) as Age.
 assert (Hm:(2*lin3e259_index.markerAt 2 C<=S C)%nat) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 unfold lx. rewrite lin3h70_root.bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class LINE_ k (S C) (lin3e259_index.markerAt 2 C) ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem lx_nums k C : (7<=k)%nat -> lin3h68_root.firstOverL LINE_ k C -> (1<=C)%nat ->
 lin3e38_sz.RegSz (P k) /\ lin3e39_sz.ChSz (P k) /\ (P k mod 4=0)%nat /\ lx k C mod 4=3 /\ 0<=lx k C.
Proof.
 intros K F C1. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 destruct (lin3h70_root.bottom_readyL LINE_ k (ltac:(clear - K;lia))) as [V _]. pose proof (mark_le C C1) as MC.
 pose proof (lin3e669_align.floor_value _ _ C _ V MC) as A0. change (lin3e38_fin.lo2K k<=lx k C) in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2)%nat. unfold lin3e223_place.upperP,Pnx. lia. }
 split;[|lia].
 pose proof (lx_res k C K F C1) as Res. change (lx k C mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k) in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (lx k C) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=4*e) by (exists (4^Z.of_nat (k+5));unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (lx k C mod (4*e)) (lx k C/(4*e)). clear. intros. lia.
Qed.
Lemma mark_gap C : (1<=C)%nat -> (C-lin3e259_index.markerAt 2 C=C/2)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. Qed.
End Mass.
