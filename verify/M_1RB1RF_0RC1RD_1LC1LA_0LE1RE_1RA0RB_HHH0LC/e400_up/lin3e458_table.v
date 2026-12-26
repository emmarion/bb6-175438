From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e458_build lin3e458_defs lin3e458_eq lin3perf_tok lin3perf_tab.
From L3 Require lin3e451_plan lin3e35_kap lin3e83_law lin3e331_pack lin3e332_schedule.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition check6 :=
 match packed6 with
 | Some ks => kobsb ks first6
 | None => false end.
Definition tm6 : Z := Eval vm_compute in tmod 6.
Lemma tm6_ok : tm6 = tmod 6. Proof. vm_cast_no_check (eq_refl tm6). Qed.
Definition ahead' : list av := let s := asend 6 tm6 (ladT 1744) 7842 in [s 2; s 3; s 4; s 5; A6 (lin3e35_kap.PK 6)].
Definition last' : av := along tm6 (tk 6 (ladT 1744) 6976 1742).
Lemma whole' : atable 6 tm6 (ladT 1744) ahead' 6976 1740 (tl lin3e451_plan.six_lit) last' first6 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma whole_table : check6=true.
Proof.
 unfold check6. rewrite packed6_eq. unfold named_walk, extended6. rewrite lin3e451_plan.six_plan_lit.
 assert (H1 : (200 <= lin3e83_law.pK 6)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 assert (H2 : (0 <= 320 * lin3e83_law.uK 6 + 103 <= 2 ^ 100)%Z) by (split; apply Z.leb_le; vm_compute; reflexivity).
 assert (H3 : (0 <= 1479 * lin3e83_law.cqK 6)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 pose proof (tk_ok 6 H1 H2 H3 1744) as T.
 pose proof (atable_ok 6 H1 H2 H3 1744 tm6 tm6_ok ahead ahead' 6976 1740 (tl lin3e451_plan.six_lit) last_gap last' first6) as M.
 assert (P : Forall2 (Rv 6) ahead ahead').
 { unfold ahead, ahead'. cbv zeta. unfold asend, lin3e332_schedule.send.
   do 4 (apply Forall2_cons; [apply (aemit_ok 6 H1 tm6 tm6_ok); apply T|]). apply Forall2_cons; [unfold Rv; reflexivity|apply Forall2_nil]. }
 specialize (M P (along_ok 6 H1 tm6 tm6_ok _ _ (T _ _)) whole').
 destruct (lin3e331_pack.pack 6 ahead _) as [[ks gs]|]; exact M.
Qed.
