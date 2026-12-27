(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require TM.
From L3 Require Import e239_to_e506_start e27_to_e28_merge e30_to_e40_chk e38_to_e772_index e39_to_w08_pow e732_to_v12_mid e774_to_xu8_good.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e775_seed.
Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e9_inv lin3e772_index lin3e774_third lin3e40_w4 lin3e38_lvl.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Definition lowStart P x := 24*scale P-chargeAt P x.
End lin3e775_seed.

Module lin3e775_law.
Import lin3r_rules lin3e9_unit lin3e774_residue lin3e774_clock lin3e767_cross lin3e9_inv lin3e772_index lin3e40_w4 lin3e38_lvl lin3e525_tick
 lin3e775_base lin3e775_seed lin3e775_clock.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition priceSeek p x := seek p (lowStart p x) (KR p-3*x+6).
End lin3e775_law.
