From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_chk lin3e38_lvl lin3e466_plan lin3e338_segment lin3e344_word lin3e131_fz lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition after_frozen : cst := (K1,0,3,37589823%N,999992392%Z).
Lemma frozen_test : cchk after_marks [high_word (PL 6 2)]=Some after_frozen.
Proof. vm_compute. reflexivity. Qed.
Lemma frozen_free : Forall fzI [high_word (PL 6 2)].
Proof.
 constructor;[|constructor]. unfold high_word. cbn [fzI fzX].
 apply (fzbN_ok _ 11). vm_compute. reflexivity.
Qed.
Lemma frozen_section P gf R :
 frozen_high P gf -> SectionR [high_word P] (runsB P (Some gf) R) R.
Proof.
 intro H. exists [XO (OB (2*P+3) gf)]. split;[exact (den_word _ _ _)|].
 constructor;[split;[symmetry;apply Nat2N.id|exact H]|constructor].
Qed.
