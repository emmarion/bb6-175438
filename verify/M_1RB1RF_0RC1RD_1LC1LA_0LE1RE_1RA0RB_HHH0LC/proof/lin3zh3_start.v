From L3 Require Import e110_to_h08_path e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e185_to_e650_third e246_to_i25_sizes e319_to_zh1_entry
 e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final e472_to_e741_even e491_to_e706_join e522_to_e566_weight
 e547_to_h17_limit e549_to_i12_two e565_to_exv_law e569_to_e597_land e570_to_e617_path e583_to_e619_place e585_to_e684_depth e601_to_zh2_arm
 e619_to_e762_size e619_to_zh0_arrive e629_to_e636_short e74_to_e196_spill e92_to_e509_factor.
(* Level 6, the arrival to its end: the contact row profile k 0 armed and paid: lin3e762_post.shifted_start with the train over d4K; then the real entry of level 6 *)
From BusyCoq Require TM.
From L3 Require lin3e35_kap lin3e27_geo.
From L3 Require lin3e221_loop lin3e41_tow.
Import lin3e221_loop lin3e584_plan lin3e91_chain lin3e606_gate lin3e615_edit lin3e623_detail lin3e617_path lin3e584_row lin3e41_tow lin3e689_next
 lin3e688_leaf lin3e688_law lin3e687_range.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e626_kind lin3e42_fast lin3e629_move lin3e638_origin lin3e684_depth lin3e762_size lin3e630_paid lin3e638_slots lin3zh0_arrive.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude amount profile rowClock lin3e20_zone.Pnx sendAt paidRows dP p6 e6.
Definition atPaid6 n bare q rho dst :=
 let k:=level n in let e:=e6 k in
 let s:=nextKind (Swept bare) rho in let p:=nextSize (Swept bare) q e rho in
 exists D digit,length D=2 /\ due D 3 /\
 postShort n D (profile k 0) (amount k 0) s p digit (k-1) dst.
Lemma clock6 k x : 6<=k -> lin3e550_first.firstPrice k x -> g6 k=lin3e570_row.rowIn (profile k 0) (amount k 0).
Proof.
 intros K X.
 assert (A:r6 k=lin3e566_law.thirdValue k 0) by exact (lin3e597_fund.start_regular k x K X).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (lin3e583_link.prior_link _ _ _ (lin3e597_link.regular_third_link k x y _ K X Y (le_n _))) as L.
 assert (Nx:lin3e572_step.nextRow (d6 k) (profile k 0)) by (rewrite profile_zero;exact (proj1 L)). destruct Nx as (_ & D & E).
 unfold g6,lin3e570_ready.childClock,lin3e570_row.rowIn,lin3e566_weight.childTerm. rewrite D,E.
 change (amount k 0) with (lin3e572_step.nextBase (d6 k) (lin3e566_law.thirdValue k 0)). rewrite <-A. reflexivity.
Qed.
Local Transparent lin3e20_zone.Pnx dP.
Lemma budget6 k bare j gd rho : 6<=k -> fits6 k bare j gd ->
 lin3e631_shape.widthBudget (nextKind (Swept bare) rho) (nextSize (Swept bare) j (e6 k) rho) (S (lin3e20_zone.Pnx (dP (profile k 0)))) k.
Proof.
 intros K (_ & J & _). assert (L:k<=lin3e35_kap.P0K k) by (pose proof (lin3e92_crossz.lK_lin k ltac:(lia));change (k<=N.to_nat (23*lin3e35_kap.lK k+4));lia).
 destruct (prices6 k) as [E1 E2]. pose proof (size6 k) as E3. pose proof (proj1 (lin3e596_reserve.reserve_prices k)) as E4. pose proof (lin3e514_deficit.exponent_distance k) as E5.
 assert (E6:dP (profile k 0)=4*dP (d6 k)+8) by (change (dP (profile k 0)) with (lin3e20_zone.Pnx (dP (d6 k)));unfold lin3e20_zone.Pnx;lia).
 assert (E7:lin3e514_deficit.upstairs k=32*lin3e35_kap.P0K k+72) by (unfold lin3e514_deficit.upstairs,lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK;lia).
 unfold lin3e20_zone.PEof in E5. unfold lin3e618_range.sizeLimit in J.
 unfold lin3e631_shape.widthBudget,lin3e628_ratio.stableSize,nextKind,nextSize,lin3e20_zone.Pnx,lin3e476_step.far_plain. cbn iota.
 destruct bare;cbn [lin3e605_split.farSize] in *;
   destruct (Nat.eqb rho _);cbn [lin3e628_ratio.slack];
   try (destruct (Nat.eqb rho 1));repeat split;try trivial;lia.
Qed.
Lemma space_contact k : 6<=k -> lin3e521_scale.spacing (dP (profile k 0)) (e6 k).
Proof.
 intro K. pose proof (lin3e681_scale.scale_large6 k K) as Lg. destruct (prices6 k) as [E1 E2]. pose proof (size6 k) as E3. pose proof (proj1 (lin3e596_reserve.reserve_prices k)) as E4. pose proof (lin3e514_deficit.exponent_distance k) as E5.
 assert (E6:dP (profile k 0)=4*dP (d6 k)+8) by (change (dP (profile k 0)) with (lin3e20_zone.Pnx (dP (d6 k)));unfold lin3e20_zone.Pnx;lia).
 assert (E7:lin3e514_deficit.upstairs k=32*lin3e35_kap.P0K k+72) by (unfold lin3e514_deficit.upstairs,lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK;lia).
 unfold lin3e521_scale.spacing,lin3e20_zone.PEof in *. lia.
Qed.
Local Opaque lin3e20_zone.Pnx dP.
Theorem ready6 k bare q gd v x :
 let d:=profile k 0 in let P:=dP d in let g:=g6 k in
 6<=k -> k<60 -> lin3e550_first.firstPrice k x -> fits6 k bare q gd -> lin3e621_exit.exitBand q (e6 k) v ->
 lin3e619_short.armed d (snd6 k v) (g 0) (g 1) (g 2) (lin3e570_row.rowPrice d (amount k 0) 2) /\
 (4*lin3e229_hit.hitY P (g 0%nat) (g 1%nat) (lin3e570_row.rowPrice d (amount k 0) 2%nat)<=lin3e93_sweep.p4 (2*S P+2))%Z.
Proof.
 intros d P g K W X G B.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (lin3e583_link.prior_link _ _ _ (lin3e597_link.regular_third_link k x y _ K X Y (le_n _))) as L.
 destruct L as (_ & _ & _ & _ & _ & _ & _ & _ & T & _).
 destruct (lin3zh2_arm.start0 k K) as (_ & _ & _ & D).
 destruct (lin3e614_gate.wide_row_gate (d6 k) (r6 k) 0 v d (regA_PL k 3 ltac:(lia)) eq_refl (regA_PL k 4 ltac:(lia)) D (T 0 (Nat.le_0_l _)) (proj1 (band6 k bare q gd v K G B))) as (_ & Seed & _).
 destruct (lin3zh2_arm.arm0 k (snd6 k v) K W Seed) as [A H].
 unfold g. rewrite (clock6 k x K X). exact (conj A H).
Qed.
Theorem start6 n bare q gd rho src :
 let k:=level n in k<60 ->
 Inv6 n bare q gd rho src -> fits6 k bare q gd ->
 exists dst,src -[tm]->+ dst /\ atPaid6 n bare q rho dst.
Proof.
 intros k W A G. assert (K:6<=k) by (destruct A as (N & _);unfold k,level;lia).
 destruct (merge6 n bare q gd rho src W A G)
   as (s & Run & R & v & D & x & Rear & B & X & Len & Due & H & Gap & Pending). fold k in Rear,B,X,Gap,Pending.
 destruct (ready6 k bare q gd v x K W X G B) as (Armed & Hit).
 destruct (detailed_request n (Fb1R (S n)) R D (profile k 0) (g6 k) (snd6 k v)
    s x (e6 k) _ K X H Pending Due Armed Gap Hit (space_contact k K))
    as (row & c & Move & W1 & O & N & T).
 rewrite swept_transition in Rear.
 pose proof (budget6 k bare q gd rho K G) as Size.
 assert (Reg:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 destruct (next_visit n D _ _ 2 row _ _ (e6 k) c R x K X H Reg (proj1 Size) Rear W1 N)
   as (digit & a & Rt & u & dst & Dig & Low & Date & Tail & _ & Pay & Path & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Move Path))|].
 unfold atPaid6. fold k. exists D,digit. split;[exact Len|]. split;[exact Due|].
 unfold postShort. replace (S (k-1)) with k by lia. split;[exact Size|]. split;[exact Low|].
 exists Rt,u,(paidRows u row). split;[exact Tail|]. split;[exact Pay|].
 rewrite (clock6 k x K X) in Armed,O,End. split;[|exact End].
 pose proof (armed_present _ (amount k 0) _ _ Armed) as Z0.
 exact (after_payment _ _ 3 _ row u _ Reg (proj1 (proj1 (proj1 (proj2 (proj2 Armed)))))
    eq_refl Z0 O T Pay).
Qed.
(* The real machine: from the blank tape to the contact row of level 6 paid *)
Theorem six_paid : exists dst,c0 -[tm]->+ dst /\ atPaid6 2 false lin3zh1_entry.q6 1 dst.
Proof.
 destruct lin3zh1_entry.entry6 as (gd & src & Run & _ & A & G).
 destruct (start6 2 false lin3zh1_entry.q6 gd 1 src ltac:(change (6<60);lia) A G) as (dst & Path & P).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Path) P).
Qed.
