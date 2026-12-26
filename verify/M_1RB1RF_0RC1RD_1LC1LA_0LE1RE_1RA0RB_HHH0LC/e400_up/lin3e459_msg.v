From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e220_choice lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e332_schedule lin3e457_open lin3e333_return lin3e458_defs lin3e457_named lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tail3 := [JMc 1 125604 125605;JMc 1 125604 125605;JMc 3 251208 251209].
Definition word6 := JOc (OBb 125603 3 502420 502421).
Definition joinN ka i t := (Z.to_N (fastGain ka i (2+t)-3)+3)%N.
Lemma joinN_eq ka i t : 3<=ka -> joinGap ka i t=joinN ka i t.
Proof.
 intro K. unfold joinGap,joinN,countM.
 rewrite fastGain_eq,Nat2N.inj_add by exact K. lia.
Qed.
Lemma tag23 : gapb (send 6 6974 1742) 1 125604 125605=true /\
 gapb (send 6 6974 1743) 1 125604 125605=true.
Proof. split;vm_cast_no_check (eq_refl true). Qed.
Lemma wide_tag : gapb (joinN 6 6974 1742) 3 251208 251209=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
From L3 Require Import lin3e458_shape lin3e107_cfold lin3e130_cy lin3e93_sweep.
Local Open Scope nat_scope.
Definition after3 : cst := (KE,1,3,27415254%N,999993670%Z).
Definition after_word : cst := (K1,0,3,27540860%N,999993662%Z).
Lemma tags_test : cchk output6 tail3=Some after3.
Proof. vm_compute. reflexivity. Qed.
Lemma word_test : cchk after3 [word6]=Some after_word.
Proof. vm_compute. reflexivity. Qed.
Definition last_markers := map XM (pending6 entryGap).
Local Opaque gapb joinN send.
Lemma tags_fit : Forall2 inItB last_markers (map toIt tail3).
Proof.
 destruct tag23 as [D E].
 assert (G:gapb entryGap 3 251208 251209=true).
 { unfold entryGap. rewrite joinN_eq by lia. exact wide_tag. }
 unfold last_markers,pending6,tail3. cbn [map].
 constructor;[exact (gapb_ok _ _ _ _ D)|]. constructor;[exact (gapb_ok _ _ _ _ E)|].
 constructor;[exact (gapb_ok _ _ _ _ G)|constructor].
Qed.
Theorem pass3 s : fitsT s (toT output6) ->
 exists dst, fitsT dst (toT after3) /\
 StepOKC s (trailR (pending6 entryGap)) (ilen last_markers) dst.
Proof.
 intro H. destruct (TG_fold _ _ _ (cchk_ok _ _ _ tags_test ltac:(repeat constructor)) _ _ tags_fit H)
    as (dst & V & F).
 exists dst. split;[exact F|]. exact (sweep_lawCY _ _ _ V).
Qed.
