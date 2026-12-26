From L3 Require lin3e549_bounds lin3e551_gap lin3e565_seed lin3e599_lift lin3e614_tower lin3e617_path lin3e687_plan lin3e688_plan.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e599_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e597_height.contactHeight lin3e584_plan.altitude lin3e93_sweep.p4.
From L3 Require Import lin3e687_plan lin3e688_plan lin3e614_tower.
Local Open Scope nat_scope.
Local Opaque lin3e687_row.dbAt lin3e612_all.exitRear.
From L3 Require Import lin3e617_path lin3e599_lift lin3e549_bounds lin3e551_gap.
Local Open Scope nat_scope.
Lemma call_hours z :
 S (localAsk z)+3=duration (S (S z)).
Proof.
 assert (A:forall d,Nat.iter d parentDate 4+4=duration d).
 { intro d. induction d as [|d IH];[reflexivity|].
   change (parentDate (Nat.iter d parentDate 4)+4=4*duration d).
   change (9+4*(Nat.iter d parentDate 4)+3+4=4*duration d). lia. }
 unfold localAsk. pose proof (A (S (S z))). lia.
Qed.
Lemma caller_time ds :
 clockAt ds 3+3=6*4^(length ds).
Proof.
 induction ds as [|d ds IH];[reflexivity|].
 change (lin3e565_seed.thirdDate (clockAt ds 3)+3=6*4^S (length ds)).
 rewrite Nat.pow_succ_r'. unfold lin3e565_seed.thirdDate. lia.
Qed.
Lemma request_hours ds z : length ds=S (S (S z)) ->
 clockAt ds 3=S (localAsk z)+2*duration (S (S z)) /\
 callDate (clockAt ds 3-1)+5=1536*4^z.
Proof.
 intro E. pose proof (caller_time ds) as C. rewrite E,!Nat.pow_succ_r' in C.
 pose proof (call_hours z).
 assert (D:forall d,duration d=8*4^d).
 { intro d. induction d as [|d IH];[reflexivity|].
   change (4*duration d=8*4^S d). rewrite Nat.pow_succ_r'. lia. }
 specialize (D (S (S z))). rewrite !Nat.pow_succ_r' in D.
 unfold callDate. split;lia.
Qed.
Lemma touch_launch z : S (touchDate z)=launch (S (localAsk z)).
Proof.
 change (S (callDate (localAsk z))=launch (S (localAsk z))).
 unfold callDate,launch. lia.
Qed.
