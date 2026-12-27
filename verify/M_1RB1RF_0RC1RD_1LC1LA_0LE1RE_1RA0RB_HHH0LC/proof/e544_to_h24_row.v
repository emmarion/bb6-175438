(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e491_to_e706_join
 e499_to_e512_hit e522_to_e566_weight e527_to_e595_birth e547_to_h17_limit e74_to_e196_spill e83_to_e89_tokj e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e544_align.
Import lin3e20_zone lin3e540_blocks lin3e227_start lin3e544_head lin3e544_restore.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR.
Theorem preserve_root ka Q q a p z b e w :
 6<=ka -> rootShape ka Q z -> schedule ka Q q a p z b e w ->
 rootShape ka (Q+q) w.
Proof.
 intro K. revert Q a p z. induction q as [|q IH];intros Q a p z X T.
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exact X.
 - destruct T as (f & h & u & V & T). rewrite Nat.add_succ_r.
   exact (IH _ _ _ _ (visit_root _ _ _ _ _ _ _ _ K V X) T).
Qed.
Lemma root_seed ka j : rootShape ka 0 (zStart ka j).
Proof.
 exists (@nil Z),(N.of_nat (j-2)),(@None N),(@None N),(@nil lev).
 split;[reflexivity|]. split;[constructor|]. split;[reflexivity|split;reflexivity].
Qed.
End lin3e544_align.

Module lin3e548_count.
Import lin3e221_loop lin3e525_relay lin3e540_blocks lin3e227_start lin3e540_entry lin3e544_align lin3e546_gate lin3e92_crossz lin3e83_law
 lin3e548_required lin3e547_unit lin3e547_bounds lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e252_amount.budget4 lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma psize k : 6<=k -> (3000+1000*Z.of_nat k<=pK k)%Z.
Proof.
 intro K. pose proof (uK_l k ltac:(lia)) as U. unfold uK in U. rewrite pK_l.
 assert (H:(12000+3000*Z.of_nat k<=23*4^Z.of_nat k)%Z).
 { clear U. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma stack_size n :
 let k:=level n in
 (pK k-2*Z.of_nat k-8<=4*Z.of_nat (cntA (S n) false))%Z.
Proof.
 intro k. pose proof (kL_closed (S n)) as L.
 pose proof (uK_l k ltac:(unfold k,level;lia)) as U. unfold uK in U. rewrite pK_l.
 replace (Z.of_nat k) with (Z.succ (Z.of_nat (S n+2))) in U by (unfold k,level;lia).
 rewrite Z.pow_succ_r in U by lia.
 unfold cntA. destruct (Nat.even (S n));unfold k,level in *;lia.
Qed.
Theorem ceiling_count n q :
 let k:=level n in 6<=k -> rootLimit k q ->
 8*(36+8*S q)<7*cntA (S n) false /\ roomAt n (S q).
Proof.
 intros k K L. pose proof (stack_size n) as X. fold k in X.
 pose proof (psize k K) as H.
 assert (D:(slow q+2*Z.of_nat k+162<pK k)%Z).
 { destruct (lt_dec 0 q).
   - apply Z.lt_nge. intro A. exact (late_date k q K l A L).
   - unfold slow. lia. }
 unfold slow in D. unfold roomAt,margin,smallIndex. fold k. lia.
Qed.
Theorem reserve_for_room n q j a e w :
 let k:=level n in 6<=k ->
 schedule k 0 (S q) true (firstHeight k) (zStart k j) a e w ->
 8*(36+8*S q)<7*cntA (S n) false /\ roomAt n (S q).
Proof.
 intros k K T.
 exact (ceiling_count n q K (scheduled_limit _ _ _ _ _ _ _ _ _ K (root_seed k j) T)).
Qed.
End lin3e548_count.

Module lin3e551_call.
Import lin3e258_forecast lin3e257_measured lin3e549_bounds lin3e545_date lin3e544_align lin3e540_blocks lin3e540_entry lin3e227_start lin3e551_path
 lin3e551_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR.
Lemma scheduled_gap ka u j b e w :
 6<=ka -> schedule ka 0 (launch u) true (firstHeight ka) (zStart ka j) b e w ->
 restoredHead ka u w.
Proof.
 intros K T. replace (launch u) with (4*S u+4) in T by (unfold launch;lia).
 destruct (split_schedule ka 0 (4*S u) 4 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exact (gap_restored ka u a p z b e w d K R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed ka j) S0) D).
Qed.
Definition onCall ka u w := lin3e258_forecast.emit (lowD ka 3) (sight ka (callDate u) w).
Local Opaque lin3h15_e504_hist.due lin3e257_forget.moveR.
End lin3e551_call.

Module lin3e559_return.
Import lin3e41_tow lin3e544_align lin3e505_step lin3e540_touch lin3e281_clear lin3e551_read lin3e544_head lin3e540_start lin3e558_chain lin3e526_test
 lin3e514_refresh lin3e559_bill.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma single_visible d row r y :
 let z:=zoneT [d] (cleared [d] [row] r y) [] in
 tl z=[] /\ exists m, visible z=(m,(y-2)%N,None,None).
Proof.
 intros z. split;[reflexivity|]. unfold z. cbn [cleared zoneT]. unfold empty_row.
 rewrite visible_row. eexists. reflexivity.
Qed.
Lemma after_short k j :
 6<=k -> openingFour k j ->
 firstReturn k j=line k 4 (refreshed 2 (firstToken k j)) [].
Proof.
 intros K O.
 pose proof (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) O) as R.
 change (rootShape k 4 (firstReturn k j)) in R.
 destruct (single_visible (descriptor k) (requestRow k j) (atDate k 3)
    (Z.to_N (firstValue k j))) as (T & m & Y).
 change (tl (firstReturn k j)=[]) in T.
 change (visible (firstReturn k j)=(m,(Z.to_N (firstValue k j)-2)%N,None,None)) in Y.
 assert (V:(Z.to_N (firstValue k j)-2)%N=N.of_nat (firstToken k j-2))
    by (unfold firstToken;lia).
 rewrite V in Y.
 destruct R as (rs & G & a & b & t & E & _ & W & _).
 rewrite E in T,Y. rewrite visible_row in Y. change (t=[]) in T.
 injection Y as _ U X L. subst G a b t. rewrite E,W. reflexivity.
Qed.
End lin3e559_return.

Module lin3e578_head.
Import lin3e41_tow lin3e288_reserve lin3e27_geo lin3e39_inst lin3e257_budget lin3e549_weight lin3e255_tick lin3e257_measured lin3e223_place
 lin3e549_bounds lin3e549_second lin3e545_date lin3e544_align lin3e540_entry lin3e551_read lin3e227_start lin3e551_path lin3e551_gap lin3e551_call
 lin3e544_head lin3e540_blocks lin3e556_head lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_gate.outR lam3 kap3K atR moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token lin3e525_tick.lastPaid.
Local Transparent lin3e257_exit.exitR.
Definition rootCall k u z :=
 rootShape k (callDate u) z /\
 exists v,restoredHead k u v /\
   sight k (callDate u) z=atR (lowD k 3) 3 (sight k (launch u) v).
Lemma from_schedule k u j b e w :
 6<=k -> schedule k 0 (callDate u) true (firstHeight k) (zStart k j) b e w ->
 rootCall k u w.
Proof.
 intros K T. split;[exact (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) T)|].
 destruct (split_schedule k 0 (launch u) 3 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exists z. split;[exact (scheduled_gap _ _ _ _ _ _ K S0)|].
 exact (sight_path k (launch u) 3 a p z b e w d K ltac:(unfold launch;lia) R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) S0) D).
Qed.
Lemma call_fields k u z :
 rootCall k u z -> visible z=expected k u /\
 exists G,rich (upperP k) G /\ Z.of_N G=normalGap k u /\ onCall k u z=rootSend k u G.
Proof.
 intros (_ & v & (G & E & F & H) & A).
 unfold sight in A. rewrite E in A. split.
 - unfold expected. rewrite <-H,N2Z.id. exact (f_equal (@snd Z fields) A).
 - exists G. split;[exact F|]. split;[exact H|].
   unfold onCall,sight. rewrite A. reflexivity.
Qed.
Local Transparent kap3K.
Lemma as_upper k r :
 upMass (lowD k 3) r=vL lam3 (kap3K k) r.
Proof.
 rewrite lam3_eq,kap3K_eq. unfold upMass.
 refine (f_equal2 (fun l c=>vL l c r) _ _).
 - apply f_equal. reflexivity.
 - cbv beta iota zeta delta [lowD root dlam dkap dP]. reflexivity.
Qed.
End lin3e578_head.

Module lin3e578_gap.
Import lin3e27_geo lin3e257_budget lin3e549_field lin3e257_measured lin3e534_land lin3e549_bounds lin3e551_read lin3e551_path lin3e551_gap
 lin3e504_hist lin3e557_fields lin3e257_forget lin3e578_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K atR moveR lin3h15_e504_hist.due lin3h15_e505_pay.exitPay lin3e257_div.token
 lin3e525_tick.lastPaid core0 lin3e549_fee.fromRow.
Local Transparent lin3e257_exit.exitR.
Lemma gap_cycle ka u G z w :
 6<=ka -> visible z=(2*S u,G,None,None) -> fundedHead ka w ->
 sight ka (4*S u+4) w=atR (lowD ka 3) 4 (sight ka (4*S u) z) ->
 restoredHead ka u w.
Proof.
 intros K V B E. rewrite (start_sight _ _ _ _ K V) in E.
 destruct (fields_cycle (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G
   ltac:(change (2<=lam2)%Z;unfold lam2;lia) ltac:(lia)) as (_ & _ & A & _).
 rewrite A in E. apply (f_equal (@snd Z fields)) in E.
 cbn [sight cycleInput snd] in E.
 rewrite (core_id (lowD ka 3) ka u eq_refl eq_refl) in E.
 set (v:=core0 ka u) in *.
 exists (paidGap (lowD ka 3) v). split.
 - unfold launch. rewrite (proj1 (markers_four (S (S u)))),E.
   replace (2*S (S u)) with (S (S (S (2*u+1)))) by lia. reflexivity.
 - unfold fundedHead in B. rewrite E in B. cbn [fst snd] in B.
   split;[exact B|]. exact (restored_token (lowD ka 3) v B).
Qed.
Local Transparent atR.
Lemma gap_call k u z w :
 6<=k -> rootCall k u z -> sent k (callDate u) z w -> restoredHead k (S u) w.
Proof.
 intros K T A. pose proof (proj1 (call_fields _ _ _ T)) as X.
 rewrite request_fields in X by exact K.
 assert (B:fundedHead k w) by (apply (proj2 A);rewrite X;reflexivity).
 destruct T as (_ & v & (G & V & _) & E).
 unfold launch in V. rewrite (proj1 (markers_four (S (S u)))) in V.
 pose proof (sight_step _ _ _ _ K A) as Y. rewrite E in Y.
 apply (gap_cycle k (S u) G v w K V B).
 replace (4*S (S u)+4) with (S (callDate u)) by (unfold callDate;lia). exact Y.
Qed.
End lin3e578_gap.

Module lin3h24_row.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e526_stop lin3e526_scan lin3e558_action lin3e288_reserve lin3e288_class lin3e297_saved lin3e274_return
 lin3e229_hit lin3e276_stop lin3e277_rows lin3e258_forecast lin3e257_budget lin3e257_gate lin3e271_full lin3e557_hit lin3e525_tick lin3e42_fast
 lin3e20_zone lin3e41_tow lin3e34_tr lin3e28_cert.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill outR hitValue hitY train_cost save.
Fixpoint carries d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    G=sixGap (dP d) /\ fullRow d r rs g gf /\
    match ds,t with
    | [],[] => (5<=dP d)%nat /\ short_input (dP d) (lastPaid (dP d) r rs) g gf
    | e::es,z::zs => dP e=Pnx (dP d) /\ carries e es z zs (further (dP d) (lastPaid (dP d) r rs) g gf)
    | _,_ => False
    end
 | _ => False
 end.
Theorem carries_stops d ds row t r : carries d ds row t r -> stops d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t;[|contradiction]. cbn [stops]. split;[exact (row_charged _ _ _ _ _ F)|].
   cbn [brief last_test]. rewrite <-Eq. exact L.
 - intros (-> & F & L). pose proof F as ((_ & _ & Eq) & _).
   destruct t as [|z zs];[contradiction|]. destruct L as [E U].
   cbn [stops]. split;[exact (row_charged _ _ _ _ _ F)|]. split;[exact E|].
   replace (forecast d r (brief (rs,sixGap (dP d),Some g,Some gf)))
     with (further (dP d) (lastPaid (dP d) r rs) g gf);[exact (IH _ _ _ _ U)|].
   rewrite Eq. reflexivity.
Qed.
Lemma linear_quad P : (2<=P)%nat -> 16*Z.of_nat P+26<=4*4^Z.of_nat P.
Proof.
 induction P as [|P IH];[lia|]. intro H. destruct (Nat.eq_dec P 1) as [->|N];[cbn;lia|].
 specialize (IH ltac:(lia)). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem second_full e G a b c r rs :
 let P:=dP e in let d:=lastPaid P r rs in
 LvD e -> RegA P -> scanned e r rs -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P ->
 b<=d -> 4*d<=4^Z.of_nat P ->
 winC (2*S P+2) (dkc e) (djc e) (dkk e) (Z.to_N (hitY P b c d) mod 4^N.of_nat (S (djc e)))=true ->
 fullRow e r rs (train_cost P b c) (save P G a b) /\
 4*hitValue P d (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P d D R Sc Ri A B Bu C Cu O Du W.
 pose proof (max_width _ D) as M. fold P in M.
 assert (P2:(2<=P)%nat) by (destruct R as [[X _] _];lia).
 pose proof (linear_quad P P2) as Lq.
 assert (E:hitValue P d (Z.of_N (train_cost P b c))=hitY P b c d).
 { unfold P. rewrite (train_price e b c D B C). apply hit_closed. exact (proj1 R). }
 set (q:=4^Z.of_nat P) in *. assert (Q:0<q) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:hitY P b c d=q*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c).
 { Local Transparent hitY. unfold hitY. reflexivity.
}
 assert (Y0:0<=hitY P b c d).
 { rewrite Y. assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia. }
 assert (Y1:4*hitY P b c d<=p4 (2*S P+2)).
 { rewrite Y,p4_eq. replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
   rewrite !Z.pow_add_r by lia. fold q. change (4^4) with 256.
   assert (q*(4*d)<=q*q) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (0<=q*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (1*q<=q*q) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 split;[|rewrite E;exact Y1].
 split;[exact Sc|]. split;[exact (cost_floor e b c D B C)|].
 assert (T:2*hitValue P d (Z.of_N (train_cost P b c))<=5*4^Z.of_nat (2*S P+2)).
 { rewrite E. rewrite p4_eq in Y1. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S P+2)) ltac:(lia) ltac:(lia)). lia. }
 split;[|split].
 - unfold lands. cbv zeta. fold P. fold d. rewrite E. split;[exact Y0|]. split;[rewrite E in T;exact T|exact W].
 - exact (rich_gap P G a b R Ri A Bu).
 - fold P. apply (return_reserve P (dM e) d _ R M);[lia|exact T].
Qed.
Lemma short_last P G a b x g :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) -> 2*(Z.of_N G+4*a)<p4 (S (Pnx P)) ->
 short_input P x g (save P G a b).
Proof.
 intros R A B U H L. split;[exact H|].
 pose proof (proj2 (saved_bounds P G a b R A B U)). lia.
Qed.
End lin3h24_row.
