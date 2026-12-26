From L3 Require lin3e267_class lin3e270_range lin3e27_geo lin3e302_pure lin3e39_inst lin3e41_fin lin3e41_tow lin3e581_range lin3e9_inv lin3h32_line lin3i27_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e27_geo lin3e41_fin lin3e302_pure lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3e39_inst lin3e9_inv.
Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Open Scope Z_scope.
Lemma lam_sixteen i : (16 | lamT i).
Proof.
 induction i as [|i [q Q]].
 - exists (lamT 0/16). vm_compute. reflexivity.
 - rewrite lamT_S. generalize dependent (lamT i). intros l Q. unfold lamNext. rewrite Q. exists (16*q*q*muL (q*16)*muL (q*16)). ring.
Qed.
Lemma cf_sixteen l : (16 | l) -> (16 | cfL l 4 1).
Proof.
 intros [q Q]. unfold cfL. change (4-1)%nat with 3%nat. change (Z.of_nat 3) with 3. rewrite Q. generalize (muL (q*16)^Z.of_nat 1). intro m.
 exists (m*(256*q^3)). ring.
Qed.
Lemma desc_lam ka i c h a b w : exists n,dlam (lin3e267_class.descriptor ka i c h a b w)=lamT n.
Proof. eexists. reflexivity. Qed.
Lemma mz_two h : lin3e9_inv.mZ (S (S h))=16*lin3e9_inv.mZ h.
Proof. unfold lin3e9_inv.mZ. replace (Z.of_nat (S (S (S h)))) with (Z.of_nat (S h)+2) by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16. ring. Qed.
Theorem row_digits ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j :
 (lin3e9_inv.mZ (lin3e581_range.childH ka (S i0)) | 15*W0) ->
 (lin3e9_inv.mZ (lin3e581_range.childH ka (S (i0+j))) | 15*lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j).
Proof.
 intro B. induction j as [|j IH].
 - rewrite Nat.add_0_r. exact B.
 - replace (lin3e581_range.childH ka (S (i0+S j))) with (S (S (lin3e581_range.childH ka (S (i0+j))))) by (unfold lin3e581_range.childH,lin3e270_range.span;lia).
   rewrite mz_two. cbn [lin3i27_rect.WT].
   destruct (lin3i27_rect.row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E).
   destruct (desc_lam ka (i0+j) c h a b w) as [n L]. rewrite <-E in L.
   destruct (cf_sixteen _ (lam_sixteen n)) as [q Q]. rewrite <-L in Q.
   destruct IH as [z Z0]. revert Q Z0.
   generalize (lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j).
   generalize (cfL (dlam (lin3i27_rect.rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw j)) 4 1).
   generalize (factor (dP (lin3i27_rect.rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw j)) (dlam (lin3i27_rect.rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw j))).
   generalize (lin3e9_inv.mZ (lin3e581_range.childH ka (S (i0+j)))). clear. intros m f c w Q Z0.
   exists (f*q*z). transitivity (f*q*16*(15*w)). { rewrite Q. ring. } rewrite Z0. ring.
Qed.
