From L3 Require lin3e20_zone lin3e257_budget lin3e258_forecast lin3e276_stop lin3e277_rows lin3e34_tr lin3e41_tow lin3e525_tick lin3e526_scan lin3e577_tick lin3e582_child lin3e582_path lin3e582_route lin3e582_tick lin3h36_gate.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e582_path lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h36_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e526_scan lin3e525_tick lin3e582_route lin3e582_child lin3e582_tick lin3e582_path.
Local Open Scope Z_scope.
Lemma gate_reserved d u g gf : lin3e577_tick.carries d u g gf -> reserved d u g gf.
Proof. intros (L & R). exact (conj (old_route _ _ _ L) R). Qed.
Definition fullRoute (d:ldat) (r:Z) (rs:list Z) (g gf:N) : Prop :=
 scanned d r rs /\ (4100<=g)%N /\ reserved d (lastPaid (dP d) r rs) g gf.
Lemma full_route d r rs g gf : fullGate d r rs g gf -> fullRoute d r rs g gf.
Proof. intros (S0 & H & E). exact (conj S0 (conj H (gate_reserved _ _ _ _ E))). Qed.
Lemma route_ready d r rs g gf : fullRoute d r rs g gf -> readyRow d r rs (sixGap (dP d)) g gf.
Proof.
 intros (S0 & H & E). rewrite (proj2 (proj2 S0)) in E. destruct E as (Ro & Th & _).
 split;[exact S0|]. split;[exact (conj eq_refl H)|]. split;[exact Ro|exact Th].
Qed.
Fixpoint carriesR d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    G=sixGap (dP d) /\ fullRoute d r rs g gf /\
    match ds,t with
    | [],[] => (5<=dP d)%nat /\ lin3e276_stop.short_input (dP d) (lastPaid (dP d) r rs) g gf
    | e::es,z::zs => dP e=Pnx (dP d) /\ carriesR e es z zs (further (dP d) (lastPaid (dP d) r rs) g gf)
    | _,_ => False
    end
 | _ => False
 end.
Lemma carriesR_last d rs g gf r :
 fullRoute d r rs g gf -> (5<=dP d)%nat -> lin3e276_stop.short_input (dP d) (lastPaid (dP d) r rs) g gf ->
 carriesR d [] (rs,sixGap (dP d),Some g,Some gf) [] r.
Proof. intros F E U. exact (conj eq_refl (conj F (conj E U))). Qed.
Theorem carriesR_short d ds row t r : carriesR d ds row t r -> shortPath d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t;[|contradiction]. cbn [shortPath]. split;[exact (route_ready _ _ _ _ _ F)|].
   cbn [lin3e257_budget.brief lin3e277_rows.last_test]. rewrite <-Eq. exact L.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t as [|z zs];[contradiction|]. destruct L as [E U].
   cbn [shortPath]. split;[exact (route_ready _ _ _ _ _ F)|]. split;[exact E|].
   replace (lin3e258_forecast.forecast d r (lin3e257_budget.brief (rs,sixGap (dP d),Some g,Some gf)))
     with (further (dP d) (lastPaid (dP d) r rs) g gf);[exact (IH _ _ _ _ U)|].
   rewrite Eq. reflexivity.
Qed.
Local Open Scope nat_scope.
