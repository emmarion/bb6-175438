(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d40_to_r20_jumpc e106_to_e194_cut e110_to_h08_path e12_to_e17_bval
 e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e196_to_e205_collision e197_to_e213_contact e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e22_to_e55_even e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e27_to_e38_up e30_to_e40_chk e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core
 e491_to_e706_join e499_to_e512_hit e51_to_e111_item e522_to_e566_weight e536_to_e564_small e558_to_h89_step e570_to_e617_path e610_to_h07_all
 e645_to_x17_dig e84_to_zq_form e93_to_e612_life h20_to_h30_restart m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.

Module lin3h09_frozen.
Import Individual62 lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e299_loose
 lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e537_drive lin3e539_unwind lin3e9_inv lin3e240_guard lin3e9_ret lin3e224_rear
 lin3e227_relay lin3e20_asc lin3e25_body lin3e242_exit lin3e242_fall lin3e242_limit lin3e205_turn lin3h05_origin lin3h07_young lin3h07_all
 lin3h08_path lin3e240_size lin3e136_gap lin3e213_train lin3e213_contact lin3e93_sweep.
Lemma frozen_reserve q p I g :
 let e:=finalSize q p in let V:=(ending4 q p I-Z.of_nat (g-lin3e98_frz0.Nfz p))%Z in
 scales4 q p -> within4 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 (Z.of_nat g-16*p4 e<=gdead e V /\ gdead e V<=Z.of_nat g)%Z.
Proof.
 intros e V H M G.
 pose proof (ending_bounds _ _ _ H M) as (U0 & U). fold e in U0,U.
 pose proof (lin3e240_size.rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (lin3e38_lvk.p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 pose proof (four_pos e). pose proof (four_pos p).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Local Opaque p4.
Lemma token_word l y r : 2<=y ->
 lin3w_wipe.CHr l [2;y] [Tp] r -[tm]->* lin3w_wipe.CHr l [] (lin3w_episodes.fw [2;y] [Tp]) r.
Proof.
 intro H. eapply evstep_trans.
 - exact (lin3w_wipe.walk_step_r l 2 [y] [Tp] r (le_n _) eq_refl).
 - exact (lin3w_wipe.walk_step_r l y [] _ r H (lin3w_wipe.startsPO'_wstep 2 [Tp] (le_n _))).
Qed.
Theorem shift_tokenT n Fb Q s m Bs y r Rt z :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) s m -> ge2 Bs -> 3<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftT n Fb Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAtT n Fb Rt (S Q) z dst.
Proof.
 intros ka Young Room Carry Ge Y Gap.
 rewrite <-(peel y r Y) in Gap.
 destruct (shift_roomO true n Fb Q s m Bs (lin3w_episodes.fw [2;y] [Tp]) r Rt z
   Young Room Carry Ge (lin3d38_level0.startsPO'_fw [2;y] [Tp] eq_refl) Gap) as (dst & Move & A).
 exists dst. rewrite left_true,free_true in *. split;[|exact A].
 exact (evstep_progress_trans _ _ _ _ (token_word _ y r ltac:(lia)) Move).
Qed.
Lemma store_death e b tail : Fin tail -> exists T, mk6 *> lin3e197_span.behind e b tail=den T 0inf.
Proof.
 intro R. assert (H:Fin (mk6 *> lin3e197_span.behind e b tail)).
 { unfold lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (T & E). exists T. exact E.
Qed.
Theorem frozen_round n Fb R Q ds ss C x v c p g tail :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales4 q p -> (32*p4 e<=Z.of_nat g)%Z -> Fin tail ->
 drives (upperP ka) ds ss r C x v ->
 lin3m2_ahalf.WOv (S p) *> [S0]^^g *> tail=den R 0inf ->
 freeAtT n Fb R Q (zoneT ds ss [loose C v]) c ->
 exists y b T dst,
 (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 (b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z) /\
 mk6 *> lin3e197_span.behind e b tail=den T 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb T (S Q) (refill ds ss r y) dst.
Proof.
 intros ka r q e D B Young Room Scale Far F D0 Eq Free.
 destruct (open_upT _ _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Fb Q) R) as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 destruct (through4 q p D B g (ls (freeLeftT n Fb Q) (btoks Bs)) tail Scale Far Band Ready)
   as (out & Run & y & b & Yv & Bv & ->).
 rewrite Eq in Run. unfold contact_at in E. fold q D B in E. rewrite <-E in Run.
 destruct (store_death e b tail F) as (T & Store).
 specialize (Gap y T (upperP ka)). rewrite <-Store in Gap.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold lin3e242_limit.finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))). pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 (proj2 Yv)) as U2. clear - U2. lia. }
 destruct (shift_tokenT n Fb Q s m Bs y (lin3e197_span.behind e b tail) T _ Young Room Data Ge Y Gap)
   as (dst & Path & Out).
 assert (Res:b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z).
 { pose proof (lin3e240_guard.wake_band q D ltac:(destruct Scale;lia) (proj1 Band) (proj2 Band)) as M.
   assert (L:(Z.of_nat g-16*p4 e<=rest4 q p D g /\ rest4 q p D g<=Z.of_nat g)%Z)
     by exact (frozen_reserve q p (value q D) g Scale M Far).
   rewrite <-(proj1 Bv) in L. clear - L. lia. }
 exists y,b,T,dst. split;[exact Yv|]. split;[exact Bv|]. split;[exact Res|]. split;[exact Store|]. split;[|exact Out].
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run Path)).
Qed.
End lin3h09_frozen.

Module lin3h10_token.
Import lin3e306_descend lin3e20_zone lin3e42_fast lin3e306_gap lin3e306_contact lin3e240_guard lin3e216_room lin3e213_train lin3e246_credit
 lin3e242_fall lin3e242_limit lin3e539_limit lin3e93_sweep.
Local Open Scope Z_scope.
Lemma credit_mass q p D B : credit4 q p D B=credit4 q p D 0+Z.of_nat B.
Proof. unfold credit4. cbv zeta. rewrite !Nat2Z.inj_add. cbn [Nat.add]. lia. Qed.
Theorem frozen_upper C p x v :
 let q:=PEof C in let h:=lin3e306_descend.left_gap C v in
 RegA C -> 0<=x -> 4*x<=4^Z.of_nat C -> scales4 q p -> contact_info C x v ->
 credit4 q p (lin3e306_gap.deficit C x h) (contact_mass C x h)<=11*p4 (finalSize q p).
Proof.
 intros q h R A B S0a [[D U] _]. fold q h in D,U.
 pose proof (point_bound C x h R A B D) as M. fold q in M.
 pose proof (lin3e240_guard.wake_band q _ ltac:(destruct S0a;lia) D U) as W.
 pose proof (credit_upper q p _ 0 S0a W ltac:(pose proof (four_pos q);lia)) as T.
 pose proof (compare_p4 (S (S (S (S q)))) (finalSize q p) ltac:(unfold finalSize,scales4 in *;lia)) as G.
 rewrite !fourS in G. rewrite credit_mass. lia.
Qed.
End lin3h10_token.

Module lin3h12_token.
Import Individual62 lin3e42_fast lin3e229_hit lin3r20_round lin3e107_cfold lin3e190_merge lin3e17_val lin3e257_gate lin3b1_jump lin3e34_tr
 lin3e258_forecast lin3e276_enter lin3e230_cost lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e20_zone lin3e279_rows
 lin3t_round lin3h07_young lin3h08_path lin3e242_limit lin3e242_fall lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind
 lin3e216_room lin3e213_train lin3e529_amount lin3e233_pass lin3e233_train lin3e233_mark lin3e233_middle lin3h09_down lin3h09_side lin3e200_size
 lin3e212_upper lin3e620_mass lin3e38_lvk lin3h10_token lin3h11_token lin3e93_sweep.
Lemma last_len q p b : scales3 q p ->
 (Z.of_nat (olen1 (lastObj p b))<=Z.of_nat b+64*p4 q)%Z.
Proof.
 intros (A & J).
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id.
 lia.
Qed.
Theorem token_upper q p I B :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8192*p4 q)%Z ->
 (exitToken q p I B<=4*p4 (3+z3 q p))%Z.
Proof.
 intros H M U.
 pose proof (last_len q p (paidG p) H) as O. rewrite paidG_eq in O.
 pose proof (proj1 (proj2 (train3_range _ _ _ H M))) as T.
 assert (G:lin3e190_merge.bias [] (3+z3 q p) tE=(-4*Z.of_nat (3+z3 q p)-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [lin3r20_round.baseF tlen tc length]. lia. }
 unfold exitToken. rewrite G.
 assert (F:p4 (3+z3 q p)=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. lia. }
 destruct H as (A & D).
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as C.
 rewrite !fourS in C. pose proof (four_pos q). rewrite Nat2Z.inj_add. lia.
Qed.
Lemma stop_cap P x g gf u m :
 let q:=S (Pnx P) in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z ->
 measured_child P x g u m -> (thirdGap P gf<=p4 q)%Z ->
 (Z.of_nat (stopMass P x g gf)<=4096*p4 q)%Z.
Proof.
 intros q R X H T B.
 destruct (stop_numbers P x g gf u m T) as [_ E]. rewrite <-E.
 apply (mass_upper P x g u m _ R X H T). fold q. pose proof (four_pos q). lia.
Qed.
Fixpoint capT (ds:list ldat) (ss:list lst) r {struct ds} : Prop :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => let P:=dP d in let x:=outR d r (length rs) in
        RegA P /\ (4*x<=4^Z.of_nat P)%Z /\ (0<=hitValue P x (Z.of_N g))%Z /\
        (thirdGap P gf<=p4 (S (Pnx P)))%Z
    | _::_ => capT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => False
 end.
Local Opaque lin3e246_phase.stoppedOdd lin3e276_trail.left_labels measured_child.
Lemma fallen_cap ds : forall ss r s n l p b v dst,
 scales3 (child_size ds) p -> capT ds ss r -> fallenT ds ss r s n l p b v dst ->
 (tokT ds ss r p<=4*p4 (3+z3 (child_size ds) p))%Z.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v dst H Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & Mid & _). destruct Cap as (R & Xb & Hit & Gap).
   unfold tokT. cbn [valT massT child_size] in *.
   apply (token_upper _ _ _ _ H Mid).
   pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Z0 Gap) as U. cbv zeta in U.
   pose proof (four_pos (S (Pnx (dP d)))). lia.
 - exact (IH u _ _ _ _ p b v dst H Cap T).
Qed.
Theorem exit_cap n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 (2<=tokT (d::ds) (row::t) rr p<=4*p4 f)%Z.
Proof.
 intros ka rr f E Size Paid High H Cap (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (rows_overT _ _ _ _ _ _ R p b r mid Size Paid High Far Stop) as (mid2 & Run & Fall).
 split;[|exact (fallen_cap _ _ _ _ _ _ _ _ _ _ Size Cap Fall)].
 destruct (restoreT _ _ _ _ _ _ _ _ _ _ Size Fall) as (Bs & Low & _). revert Low. unfold rr,ka. generalize (tokT (d :: ds) (row :: t) (balanceAt (level n) (17 + 8 * Q) (2 + 2 * Q)) p). clear. intros z Low. lia.
Qed.
Theorem drive_info n Fb R Q ds ss C x v c :
 let ka:=level n in
 drives (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 freeAtT n Fb R Q (zoneT ds ss [loose C v]) c -> contact_info C x v.
Proof.
 intros ka D0 Free.
 destruct (open_upT _ _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Fb Q) R) as (mid & Move & H).
 exact (proj1 (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.
Theorem frozen_cap n Fb death s g tail Q ds ss C x v c p :
 let ka:=level n in let q:=PEof C in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z -> scales4 q p ->
 drives (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 irrFar n Fb death s g tail Q (zoneT ds ss [loose C v]) c ->
 (credit4 q p D B<=11*p4 (finalSize q p))%Z.
Proof.
 intros ka q D B Reg X0 X1 Sc Dr (_ & R & _ & Free).
 exact (frozen_upper C p x v Reg X0 X1 Sc (drive_info n Fb R Q ds ss C x v c Dr Free)).
Qed.
End lin3h12_token.

Module lin3h56_fact.
Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e299_loose lin3e558_quiet
 lin3e560_gap lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain lin3e566_core
 lin3e257_budget lin3e258_forecast lin3e274_return lin3e537_drive lin3e233_mark lin3e582_tick lin3e582_route lin3e582_child lin3e582_rows
 lin3e582_path lin3e561_cash lin3e583_lift lin3e583_block lin3h50_lift.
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
End lin3h56_fact.

Module lin3h56_stack.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e42_fast lin3e583_block lin3e570_chain lin3e570_ready lin3e565_seed lin3h53_stack
 lin3h56_fact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma cover_shiftD c P f f' k u u' a p y z :
 (forall i, i<=k -> f (u+i)=f' (u'+i)) ->
 coveredD c P f (u+k) u a p y z -> coveredD c P f' (u'+k) u' a p y z.
Proof.
 intros E C q a1 j g t L A. rewrite <-(E q ltac:(lia)). apply (C q a1 j g t ltac:(lia)).
 apply (actions_shiftD P f' f q u' u);[|exact A]. intros i Hi. symmetry. apply E. lia.
Qed.
Fixpoint linkedC (l:rowsT) (P0:nat) (f0:nat->Z) (u0 q:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' => RegA (dP d) /\ (forall i, i<=h+cnt l' q -> routePaid d r i) /\ botP l' P0=Pnx (dP d) /\
    (forall i, i<=cnt l' q -> botF l' f0 (botU l' u0+i)=childClock d r (h+i)) /\ linkedC l' P0 f0 u0 q
 end.
Theorem stack_coverD (l:rowsT) : forall c P0 f0 u0 M z t a p y,
 linkedC l P0 f0 u0 M -> stackOver l z t ->
 coveredD c (botP l P0) (botF l f0) (botU l u0+cnt l M) (botU l u0) a p y z ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 induction l as [|[[d r] h] l IH];intros c P0 f0 u0 M z t a p y Lk St C.
 - cbn in St. subst z. exact C.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   cbn [botP botF botU cnt] in C.
   apply (IH c P0 f0 u0 M y0 t a p y Lk St). rewrite EP.
   apply (cover_shiftD c (Pnx (dP d)) (childClock d r) (botF l f0) (cnt l M) h (botU l u0)).
   { intros i Hi. symmetry. exact (Ein i Hi). }
   apply (cover_childD d r c (thirdDate h+4*cnt l M) (h+cnt l M) h a p y z y0 RA
     ltac:(unfold thirdDate;lia) Pay O C).
Qed.
Lemma linkedC_linked (l:rowsT) P0 f0 u0 q : linkedC l P0 f0 u0 q -> linked l P0 f0 u0 q.
Proof.
 induction l as [|[[d r] h] l IH];[exact (fun H=>H)|].
 intros (RA & Pay & EP & Ein & Lk). exact (conj RA (conj Pay (conj EP (conj (fun i Hi=>Ein i (Nat.lt_le_incl _ _ Hi)) (IH Lk))))).
Qed.
Lemma stack_snoc (l:rowsT) d r h : forall z t v,
 stackOver l z t -> overRow d r h t v -> stackOver (l++[(d,r,h)]) z v.
Proof.
 induction l as [|[[d1 r1] h1] l IH];intros z t v St O.
 - cbn in St. subst z. exists v. exact (conj O eq_refl).
 - destruct St as (y & O1 & St). exists y. exact (conj O1 (IH y t v St O)).
Qed.
End lin3h56_stack.

Module lin3i37_bridge.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone lin3e42_fast.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation routeActions := lin3e583_pass.routeActions.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Opaque lin3e227_relay.balanceAt.
Lemma actions_ext P (f f':nat->Z) q : (forall i, f i=f' i) -> forall u a p z b e w,
 routeActions P f u q a p z b e w -> routeActions P f' u q a p z b e w.
Proof.
 intro E. induction q as [|q IH];intros u a p z b e w H;[exact H|].
 destruct H as (h & i & v & A & Y). exists h,i,v. rewrite <-(E u). exact (conj A (IH _ _ _ _ _ _ _ Y)).
Qed.
Fixpoint tcnt (l:rowsT) (qs:list nat) : nat :=
 match l with [] => 0 | _::l' => 4*tcnt l' (tl qs)+hd 0 qs end.
Fixpoint tieOK (l:rowsT) (qs:list nat) (P:nat) (g:nat->Z) (u:nat) : Prop :=
 match l with
 | [] => True
 | (d,r,h)::l' =>
    P=dP d /\ u=thirdDate h /\ (forall i, g i=rowIn d r i) /\ RegA (dP d) /\
    (forall i, i<=h+tcnt l' (tl qs) -> routePaid d r i) /\ hd 0 qs<=3 /\
    (forall v, thirdDate (h+tcnt l' (tl qs))<=v<thirdDate (h+tcnt l' (tl qs))+hd 0 qs -> rowFund d r v) /\
    tieOK l' (tl qs) (Pnx (dP d)) (childClock d r) h
 end.
Lemma stack_split (l1:rowsT) : forall l2 z t, stackOver (l1++l2) z t -> exists y, stackOver l1 z y /\ stackOver l2 y t.
Proof.
 induction l1 as [|[[d r] h] l1 IH];intros l2 z t St.
 - exists z. split;[reflexivity|exact St].
 - destruct St as (y & O & St). destruct (IH _ _ _ St) as (y2 & S1 & S2). exists y2. split;[exists y;exact (conj O S1)|exact S2].
Qed.
Local Opaque lin3h22_values.amountAt.
End lin3i37_bridge.

Module lin3h50_depth.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e525_tick lin3e570_row lin3e570_slots lin3e570_lift lin3e572_start lin3e572_nine
 lin3e583_lift lin3h50_lift.
Theorem route_birthD d r G w a p y :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routeGate d r 5 G -> narrowSeed (Pnx P) u -> emptySlots d r 5 G w [] ->
 exists z,routeActionsD P (rowIn d r) 5 4 a p y w a p y z /\
   emptySlots d r 9 (keptAt d r 5) z (singleton (Pnx P) u).
Proof.
 intros P u R G0 N E.
 destruct (action_still _ _ _ _ _ _ _ _ (new_single P p u R N) eq_refl) as (Ri & _).
 exact (route_fourD d r 5 G w a p y [] a p y _ R eq_refl G0 E
   (lin3h12_route.ascendD _ _ _ _ _ _ _ (rise_sound _ _ _ _ Ri))).
Qed.
End lin3h50_depth.
