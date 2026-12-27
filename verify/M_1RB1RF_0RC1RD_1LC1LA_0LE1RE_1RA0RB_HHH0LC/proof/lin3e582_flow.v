From L3 Require Import e110_to_h08_path e17_to_f74_low e208_to_e371_end e221_to_e613_wide e229_to_e233_mark e232_to_e493_land e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e27_to_e38_up e491_to_e706_join e577_to_h36_gate.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow lin3e558_action lin3e537_drive lin3e540_visit.
Import lin3e20_zone lin3e366_train lin3e539_limit lin3e41_tow lin3e34_tr lin3e525_tick lin3e526_scan lin3e299_loose lin3e521_scale lin3e558_quiet
 lin3e558_action lin3e257_budget lin3e258_forecast lin3e257_div lin3e537_drive lin3e233_mark lin3e281_clear lin3e280_gap lin3e529_join lin3e539_unwind
 lin3e540_cross lin3e540_visit lin3e577_tick lin3e577_action lin3e582_tick lin3e582_child lin3e582_path lin3e371_end lin3e582_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive routeAt (P:nat) (r:Z) : bool -> nat -> list lev -> bool -> nat -> list lev -> Prop :=
| ascendAt db p z w :
   goesUp P r z w -> routeAt P r db p z db p w
| shortAt d ds row ss p :
   let a:=d::ds in let b:=row::ss in
   let j:=lin3e279_rows.child_size a in let e:=sizeD j (p-2) in
   dP d=P -> shortPath d ds row ss r -> scales3 j (p-2) ->
   routeAt P r true p (zoneT a b []) false e (newRows a b r p)
| contactAt ds ss C x v p :
   drives P ds ss r C x v -> spacing C p ->
   routeAt P r false p (zoneT ds ss [loose C v]) true (dbHeight C p)
      (refill ds ss r (Z.to_nat (reward C p x v))).
Lemma include_action P r a p z b e w : actionAt P r a p z b e w -> routeAt P r a p z b e w.
Proof.
 intro H. destruct H.
 - exact (ascendAt _ _ _ _ _ _ (rise_sound _ _ _ _ H)).
 - exact (shortAt _ _ _ _ _ _ _ H (previous_short _ _ _ _ _ H0) H1).
 - exact (contactAt _ _ _ _ _ _ _ _ (descend_sound _ _ _ _ _ _ _ H) H0).
Qed.
Lemma include_wide P r a p z b e w : wideAt P r a p z b e w -> routeAt P r a p z b e w.
Proof.
 intros [H|(-> & -> & H)];[exact (include_action _ _ _ _ _ _ _ _ H)|exact (ascendAt _ _ _ _ _ _ H)].
Qed.
Lemma route_order P r a p z b e w : routeAt P r a p z b e w -> p<=e.
Proof.
 intro V. destruct V.
 - exact (le_n _).
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,endHeight. lia.
Qed.
Lemma route_stock d r rs g gf w :
 reserved d (lastPaid (dP d) r rs) g gf ->
 stocked (dP d) (dM d) (lvOf (dP d) (afterCarry (dP d) r rs g)::w).
Proof.
 intros (_ & _ & H & J). apply give_stock.
 change (B0of (dP d) (dM d)<=Z.of_N
   (Z.to_N (token (dP d) (lastPaid (dP d) r rs) g)-2))%Z. lia.
Qed.
Theorem transfer_route d r rs g gf a p z b e w :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 routeAt (Pnx P) (further P (lastPaid P r rs) g gf) a p z b e w ->
 routeAt P r a p (lvOf P s::z) b e (lvOf P (afterCarry P r rs g)::w).
Proof.
 intros P s S1 J Pay.
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 intro A. destruct A as [db p z w V|f ds row ss p v t j h D S0 M|ds ss Q x v p D Y].
 - exact (ascendAt _ _ _ _ _ _ (reserved_up d r rs g gf z w B (conj eq_refl J) F Pay V)).
 - rewrite T in S0 |- *. rewrite U.
   refine (shortAt P r d (f::ds) s (row::ss) p eq_refl _ M).
   exact (conj C (conj D S0)).
 - rewrite T in D |- *. rewrite U.
   exact (contactAt P r (d::ds) (s::ss) Q x v p (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y).
Qed.
