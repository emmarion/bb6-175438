(* lin3xs6_z_e758_meter: lin3e758_meter WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e758_meter. *)
From L3 Require lin3b2_rle lin3e107_cfold lin3e111_conv lin3e111_marg lin3e123_tg lin3e136_foldv lin3e213_train lin3e216_room lin3e608_fold lin3e683_rank lin3e714_reserve lin3xs6_z_e714_reserve lin3e727_six lin3xs6_z_e727_six lin3e757_bound lin3e757_scan lin3e758_cash lin3e758_cost lin3e758_law lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e136_foldv lin3e111_conv lin3e213_train lin3e216_room lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e93_sweep.
From L3 Require Import lin3e758_cost lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e727_six lin3xs6_z_e727_six lin3e608_fold lin3e757_bound lin3e136_foldv lin3e93_sweep.
From L3 Require Import lin3b2_rle lin3e758_law lin3e123_tg lin3e757_scan lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e758_meter.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Open Scope nat_scope.
Local Opaque p4.
Local Open Scope nat_scope.
Local Opaque rank vmk vtrain vend lin3e126_foldz.vendV lin3e131_foldw.vfrzW lin3e133_foldv.vfrzV.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
Local Open Scope nat_scope.
Local Transparent cash delta expense.
Lemma funded_low b f P q r s :
 (1<=b)%Z -> funding b f P q r s ->
 rank s=q+2 /\ (-4*p4 q<=delta s)%Z.
Proof. intros B F. exact (lin3e758_meter.funded_low 1073741824 f P q r s ltac:(lia) (lin3xs6_rel.marginF_cap b (p4 P) _ _ q r s B F)). Qed.
