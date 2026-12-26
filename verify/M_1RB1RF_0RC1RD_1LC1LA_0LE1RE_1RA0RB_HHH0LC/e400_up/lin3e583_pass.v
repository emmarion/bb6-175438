From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read lin3e558_quiet lin3e558_chain lin3e274_return lin3e582_tick lin3e582_route lin3e582_flow lin3e552_scan lin3e565_pass lin3e561_cash.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint routeActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, routeAt P (f u) a p z h i v /\
      routeActions P f (S u) l h i v b e w
 end.
Lemma route_join P f u q n a p z d g v b e w :
 routeActions P f u q a p z d g v -> routeActions P f (u+q) n d g v b e w ->
 routeActions P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
Lemma route_include P f u q a p z b e w :
 rowActions P f u q a p z b e w -> routeActions P f u q a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z A;[exact A|].
 destruct A as (c & i & t & V & R).
 exists c,i,t. exact (conj (include_action _ _ _ _ _ _ _ _ V) (IH _ _ _ _ R)).
Qed.
Lemma row_transfer d r rs x g gf a p t b e v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 routeAt (Pnx P) (further P x g gf) a p t b e v ->
 exists w m,routeAt P r a p (lvOf P (rs,sixGap P,Some g,Some gf)::t) b e w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split;[exact (transfer_route d r rs g gf a p t b e v B F D V)|].
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
