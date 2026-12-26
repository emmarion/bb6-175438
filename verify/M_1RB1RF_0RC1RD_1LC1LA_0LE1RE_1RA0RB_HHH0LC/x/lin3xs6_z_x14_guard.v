(* lin3xs6_z_x14_guard: lin3x14_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x14_guard. *)
From L3 Require lin3e20_zone lin3e41_tow lin3e714_train lin3xs6_z_e714_train lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i49_form lin3xs6_z_i49_form lin3v11_tierows lin3xs6_z_v11_tierows lin3w03_size lin3xs6_z_w03_size lin3x12_guard lin3xs6_z_x12_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e20_zone.
From L3 Require Import lin3x14_guard.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Unset Lia Cache.
Unset Nia Cache.
Definition free2G mg d r u m v f f' : Prop :=
 (forall lo hi,(Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo)%nat -> (hi+rowGrow d r u m+4<=limit (dP d))%nat -> lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo hi) /\
 lin3v11_tierows.rowFrontG2 d r u m v f=f'.
Theorem free_two mg d r u m v f f' : (Pnx (dP d)+39+rowGrow d r u m+4<=limit (dP d))%nat -> lin3xs6_z_x12_guard.freeG mg d r u m v f f' -> free2G mg d r u m v f f'.
Proof.
 intros W H. split.
 - intros lo hi Lo Hi. exact (proj1 (lin3xs6_z_v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ (proj1 (H lo hi Lo Hi)))).
 - destruct (H (Z.to_nat (mg-536870912)+(Pnx (dP d)+39))%nat 0%nat (le_n _) ltac:(clear - W;lia)) as (G & E).
   rewrite (proj2 (lin3xs6_z_v11_tierows.guard_2 _ _ _ _ _ _ _ _ _ G)). exact E.
Qed.
Theorem rows_all_two ws : forall fs mg P f lo hi, lin3xs6_z_w03_size.rowsAll2 mg P f ws fs -> (Z.to_nat (mg+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) P+39)<=lo)%nat ->
 (hi+lin3f27_fold.rowsGrow ws+4<=limit P)%nat ->
 lin3xs6_z_v11_tierows.rowsOKG2 mg P f lo hi ws /\ lin3v11_tierows.rowsFrontG2 f ws=List.last fs f.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros fs mg P f lo hi A Lo Hi.
 - destruct fs;[exact (conj I eq_refl)|destruct A].
 - destruct fs as [|f' fs];[destruct A|]. cbn [lin3xs6_z_w03_size.rowsAll2] in A. destruct A as (EP & G & EF & Rest).
   cbn [lin3f27_fold.rowsGrow] in Hi. cbn [length lin3f27_fold.liftP] in Lo.
   pose proof (lin3i49_form.lift_le (length ws) (Pnx P)) as Le. pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   pose proof (G (lo+2*length ws)%nat hi ltac:(lia) ltac:(lia)) as Gd.
   destruct (IH fs (mg+1)%Z (Pnx P) f' lo (hi+rowGrow d r u m)%nat Rest ltac:(clear -Lo;lia) ltac:(lia)) as [Ro Rf].
   cbn [lin3xs6_z_v11_tierows.rowsOKG2 lin3v11_tierows.rowsFrontG2]. rewrite EF.
   split;[exact (conj EP (conj Gd Ro))|]. rewrite Rf. destruct fs as [|g fs];[reflexivity|]. exact (lin3w03_size.last_any fs g f' f).
Qed.
