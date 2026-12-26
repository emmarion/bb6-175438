From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e37_lean lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_cert lin3e35_kap lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit lin3e16_turn lin3e94_trunc lin3e94_reg.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Lemma short_bill i xm x0 :
 expOK i 2 -> x0=256*xm+17*c1 ->
 30*remT ka i 2=R30 P0 c1 kp kc (debc P0) xm ->
 tokJ ka (i+2) 2<=14 ->
 exists g, R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) /\
           3*Z.of_nat g=14-tokJ ka (i+2) 2.
Proof.
 intros E X H T.
 pose proof (hcr_K ka K kc (debc_K ka K)) as C.
 pose proof (remT_f ka K i 2 (le_n 2) E) as F.
 pose proof (tok_div3 ka K (i+2) 2 (le_n 2) ltac:(unfold expOK in *;lia)) as B.
 pose proof (K14 ka K) as L.
 assert (A:R30 P0 c1 kp kc (debc P0) x0=30*remT ka (i+2) 2).
 { rewrite R30_aff,X. rewrite R30_aff in H. lia. }
 change (KR P+6-3*UKKv ka=14) in L.
 exists (Z.to_nat (remT ka (i+2) 2-UKKv ka)). lia.
Qed.
End EndPair.
