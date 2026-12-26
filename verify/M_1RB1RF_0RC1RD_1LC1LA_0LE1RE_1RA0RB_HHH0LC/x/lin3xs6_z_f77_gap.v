(* lin3xs6_z_f77_gap: lin3f77_gap WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f77_gap. *)
From L3 Require lin3e136_fs.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e93_sweep lin3e107_cfold lin3e111_marg lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain lin3e714_reserve lin3xs6_z_e714_reserve lin3f07_parent lin3f07_class lin3f10_guard lin3xs6_z_f10_guard.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f77_gap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma endGap_high r X kd hd y b st :
  rOK r -> 0 <= X -> lin3xs6_z_e714_reserve.margin r X kd hd y b st -> endGap st <= 8 * p4 y.
Proof. intros (R & _) HX F. exact (lin3f77_gap.endGap_high 1073741824 X kd hd y b st ltac:(unfold lin3f10_guard.rOK;lia) HX (lin3xs6_rel.marginF_cap r X kd hd y b st R F)). Qed.
