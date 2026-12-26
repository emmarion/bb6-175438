From L3 Require lin3e233_train lin3e240_guard lin3e242_fall lin3e242_limit lin3e279_rows lin3e306_contact lin3e306_descend lin3e306_gap lin3h11_token lin3h12_route.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e299_loose lin3e558_quiet lin3e560_gap lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain lin3e566_core lin3e257_budget lin3e258_forecast lin3e274_return lin3e537_drive lin3e233_mark lin3e582_tick lin3e582_route lin3e582_child lin3e582_rows lin3e582_path lin3e561_cash lin3e583_lift lin3e583_block lin3h50_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Definition exitFact (i P:nat) (r:Z) (j:nat) (t:list lev) : Prop :=
 forall d ds row ss p, t=zoneT (d::ds) (row::ss) [] -> j=S (S p) -> dP d=P ->
  shortPath d ds row ss r -> lin3e233_mark.scales3 (lin3e279_rows.child_size (d::ds)) p ->
  3+lin3e233_train.z3 (lin3e279_rows.child_size (d::ds)) p<=i ->
  strongPrice (S (lin3e233_train.z3 (lin3e279_rows.child_size (d::ds)) p))
    (Z.to_nat (lin3h11_token.tokT (d::ds) (row::ss) r p)).
Definition frozenFact (i P:nat) (r:Z) (j:nat) (t:list lev) : Prop :=
 forall ds ss C x v p, t=zoneT ds ss [loose C v] -> j=S p ->
  drives P ds ss r C x v -> lin3e240_guard.scales4 (PEof C) p ->
  RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z ->
  lin3e242_limit.finalSize (PEof C) p<=i ->
  strongPrice (S (p+PEof C))
    (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
       (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Definition stateFact i P r (a:bool) j t :=
 (a=true -> exitFact i P r j t) /\ (a=false -> frozenFact i P r j t).
Lemma transfer_factD i d r rs g gf a j z :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 stateFact i P r a j (lvOf P s::z) ->
 stateFact i (Pnx P) (further P (lastPaid P r rs) g gf) a j z.
Proof.
 intros P s S1 J Pay [X F].
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F0 & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 split.
 - intros Ea f ds row ss p -> -> D S0 M Cap. rewrite T in S0 |- *.
   exact (X Ea d (f::ds) s (row::ss) p eq_refl eq_refl eq_refl (conj C (conj D S0)) M Cap).
 - intros Ea ds ss Q x v p -> -> D Y Rg X0 X1 Cap. rewrite T in D.
   exact (F Ea (d::ds) (s::ss) Q x v p eq_refl eq_refl (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y Rg X0 X1 Cap).
Qed.
Lemma row_factD i d r rs x g gf a p t :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 stateFact i P r a p (lvOf P (rs,sixGap P,Some g,Some gf)::t) ->
 stateFact i (Pnx P) (further P x g gf) a p t.
Proof.
 intros P R B <- F L A.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exact (transfer_factD i d r rs g gf a p t B F D).
Qed.
Lemma quarter_factD i d r h G z a p y t :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exists s,routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   (stateFact i (dP d) (rowIn d r (h+3)) a p s -> stateFact i (Pnx (dP d)) (sentAt d r h G) a p t).
Proof.
 intros R H (F & L & B) (A & E & T).
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (row_factD i d _ _ _ _ _ a p t R Q (proj1 (price_position d r (h+3) M)) C L B) as K.
 rewrite <-Z0 in K. exists s.
 split;[exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))|exact K].
Qed.
Definition coveredD i P (f:nat->Z) N h a p y z :=
 forall q a1 j g t, h+q<N -> routeActionsD P f h q a p y z a1 j g t -> stateFact i P (f (h+q)) a1 j t.
Lemma cover_extD i P f f' N h a p y z :
 (forall u,h<=u<N -> f u=f' u) -> coveredD i P f N h a p y z -> coveredD i P f' N h a p y z.
Proof.
 intros E C q a1 j g t H A. rewrite <-(E (h+q)) by lia. apply (C q a1 j g t H).
 revert A. clear - E H. revert h a p y z E H.
 induction q as [|q IH];intros h a p y z E H A;[exact A|].
 destruct A as (a2 & s2 & g2 & z2 & V & A). exists a2,s2,g2,z2.
 split;[rewrite (E h) by lia;exact V|].
 apply IH;[intros u U;apply E;lia|lia|exact A].
Qed.
Theorem cover_childD d r i N M h a p y z t :
 RegA (dP d) -> thirdDate M<=N -> (forall l,l<=M -> routePaid d r l) ->
 overRow d r h z t -> coveredD i (dP d) (rowIn d r) N (thirdDate h) a p y z ->
 coveredD i (Pnx (dP d)) (childClock d r) M h a p y t.
Proof.
 intros R H F T C q a1 j g u L U.
 destruct (route_chainD d r h q z t a p y a1 j g u R (fun l B=>F l ltac:(lia)) T U) as (s & B & D).
 unfold overRow in D.
 replace (thirdDate (h+q)) with (localDate (S (h+q))) in D by (unfold thirdDate,localDate;lia).
 destruct (quarter_factD i d r (localDate (S (h+q))) (rowGap d r (h+q)) s a1 j g u R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+(h+q)));lia)
   (route_gate d r (h+q) R (F (h+q) ltac:(lia)) (F (S (h+q)) ltac:(lia))) D) as (s' & A & K).
 rewrite (route_sent d r (h+q) R (fun l B=>F l ltac:(lia))) in K. apply K.
 pose proof (C (4*q+3) a1 j g s' ltac:(unfold thirdDate in *;lia)) as Z0.
 replace (thirdDate h+(4*q+3)) with (localDate (S (h+q))+3) in Z0 by (unfold thirdDate,localDate;lia).
 apply Z0.
 apply (lin3h12_route.actions_joinD _ _ (4*q) (thirdDate h) 3 _ _ _ _ a1 j g s _ _ _ _ B).
 replace (thirdDate h+4*q) with (localDate (S (h+q))) by (unfold thirdDate,localDate;lia). exact A.
Qed.
