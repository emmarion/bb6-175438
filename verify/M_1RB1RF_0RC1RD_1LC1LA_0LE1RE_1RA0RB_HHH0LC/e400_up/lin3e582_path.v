From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e34_tr lin3e257_budget lin3e258_forecast lin3e277_rows lin3e526_stop lin3e582_child lin3e582_rows.
Local Open Scope nat_scope.
Fixpoint shortPath d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    readyRow d r rs G g gf /\
    match ds,t with
    | [],[] => last_test d r (brief row)
    | e::es,z::zs => dP e=Pnx (dP d) /\ shortPath e es z zs (forecast d r (brief row))
    | _,_ => False
    end
 | _ => False
 end.
Theorem shortPath_sound d ds row t r : shortPath d ds row t r -> run_rows d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (route_last _ _ _ _ _ _ B L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (route_lift _ _ _ _ _ _ _ _ _ _ E B (IH _ _ _ _ U)).
Qed.
Lemma previous_short d ds row t r : stops d ds row t r -> shortPath d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (conj (old_ready _ _ _ _ _ _ B) L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (conj (old_ready _ _ _ _ _ _ B) (conj E (IH _ _ _ _ U))).
Qed.
