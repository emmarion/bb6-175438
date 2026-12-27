(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d31_to_e16_pi e105_to_e707_train e106_to_e194_cut e110_to_h08_path e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e20_to_ex5_tie e210_to_e221_start e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e231_to_x06_open e232_to_e493_land e234_to_h08_back e235_to_e538_residue
 e246_to_h10_exit e246_to_h81_walk e246_to_i25_sizes e249_end_to_fall e250_to_e282_funded e250_to_e406_cover e252_to_e391_range e259_to_i38_budget
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10 e38_to_e579_speed e395_to_e761_measure e39_to_w08_pow e448_to_f23_slots
 e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e111_item e52_to_e53_q3 e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e702_to_xs8_enter e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form ex4_to_xf1_pass
 i05_to_w59_pinchs i47_to_v14_pinchs m1_to_m2_reent v15_to_x01_empty v16_foldg_to_modes w22_to_xh1_guard.
From L3 Require lin3e275_limit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.

Module lin3e250_five.
Import lin3e224_class lin3e228_loop lin3e243_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma window248 : window 5 233 56 2.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK lin3e221_start.count5.
End lin3e250_five.

Module lin3e350_issue.
Import lin3e9_unit lin3e42_fast lin3e216_room lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e214_end lin3e245_fire lin3e251_loaded
 lin3e236_deposit lin3e223_place lin3e213_train lin3e251_deposit lin3e251_offer lin3e236_fresh lin3e348_mod lin3e288_reserve lin3e252_value
 lin3e257_div lin3e39_inst lin3e350_fill lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cost_multiple ka x g rho m s inc :
 (3<=ka)%nat -> measured4 ka x g rho m s inc -> upperCost (front4 ka) s mod 4=0.
Proof.
 intros K M.
 pose proof (proj2 (measured_data4 _ _ _ _ _ _ _ M)) as E.
 change (15*Z.of_N (bOf (S (front4 ka)) s)=bill (front3 ka) x g) in E.
 pose proof (bill_four (front3 ka) x g (regA_PL ka 2 K)).
 assert (X:Z.of_nat (front4 ka) mod 4=0).
 { change (Z.of_nat (PL ka 3) mod 4=0). destruct (PL_mod4 ka 2). lia. }
 unfold upperCost. lia.
Qed.
Lemma fresh_rich P y e :
 (P+P+7<=e)%nat -> p4 e<=Z.of_nat y -> rich P (N.of_nat (y-2)).
Proof.
 intros D B. pose proof (compare_p4 _ _ D). rewrite !p4plus in H.
 change (p4 7) with 16384 in H. pose proof (four_pos P). unfold rich. nia.
Qed.
Local Open Scope nat_scope.
Theorem issued_mod ka r h u rs y a b e :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 front3 ka+front3 ka+7<=e -> (p4 e<=Z.of_nat y)%Z ->
 issued4 ka (shift3 ka (3+u) r) (fill3 ka r u rs y) a b ->
 (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z.
Proof.
 intros K F Len Al D Y (g & gf & rho & m & s & inc & St & M & _ & E).
 pose proof (cost_multiple _ _ _ _ _ _ _ K M) as C.
 pose proof (fill_mod ka r h u rs y gf K F Len Al (fresh_rich _ _ _ D Y) (f_equal snd St)).
 lia.
Qed.
End lin3e350_issue.

Module lin3e350_start.
Import lin3r_rules lin3e227_relay lin3e236_fresh lin3e241_size lin3e221_loop lin3e216_room lin3e223_cycle lin3e228_loop lin3e243_affine
 lin3e229_window lin3e243_range lin3e244_cap lin3e244_loop lin3e245_window lin3e251_loaded lin3e236_deposit lin3e251_deposit lin3e251_action
 lin3e251_resume lin3e251_loop lin3e251_offer lin3e253_space lin3e252_class lin3e252_amount lin3e252_tiny lin3e253_transfer lin3e253_offer
 lin3e253_link lin3e253_start lin3e93_sweep lin3e275_limit lin3e20_zone lin3e350_issue.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma offer_congruent ka r h u rs y Rt e :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 front4 ka+front4 ka+6<=e -> (p4 e<=Z.of_nat y<=64*p4 e)%Z ->
 offers4 ka d z y Rt
   (fun a R => exists b, (p4 e<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 e)%Z /\
    (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z /\ R=tail4 ka (waiting4 ka b) Rt /\ pre4 ka (waiting4 ka b) /\
    syncedAt ka xs (N.to_nat a) (budget4 ka (last rs 0%Z))).
Proof.
 intros z d xs K R F Len Al D B g gf rho m s inc St M Y.
 destruct (transfer4 ka r h u rs y g gf rho m s inc K R F Len Al St M Y)
    as (_ & Sync & _).
 destruct (offer_place ka d z y Rt e K ltac:(clear - D;lia) (proj1 B) g gf rho m s inc St M Y)
   as (R' & (b & Gap & Issue & ->) & Run).
 exists (stored4 ka b Rt). split;[|exact Run].
 pose proof (issued_bound ka r h u rs y _ b K F Len Al Issue) as T.
 pose proof (compare_p4 (front3 ka) e ltac:(clear - D;unfold front4,Pnx in D;lia)).
 exists b. split;[clear - B Gap T H;lia|].
 split;[exact (issued_mod ka r h u rs y _ b e K F Len Al ltac:(clear - D;unfold front4,Pnx in D;lia) (proj1 B) Issue)|].
 exact (conj (stored_eq ka b Rt) (conj (train4_room ka e b K D Gap) Sync)).
Qed.
Theorem start_congruent n N k i t m l Rt r h u rs y c j w w' e :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let v:=budget4 ka (last rs 0%Z) in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 10+length rs+u<=h -> length rs<=u ->
 (2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs))%Z ->
 front4 ka+front4 ka+6<=e -> (p4 e<=Z.of_nat y<=64*p4 e)%Z ->
 rs<>[] -> (p4 (odd4 n)<=Z.of_nat y)%Z ->
 Stack3 n N k i t m l Rt r h u (freshL rs y) c ->
 seed4 ka r h u rs y /\ allows4 ka v /\ length xs=2+length rs /\
 exists a b dst, (p4 e<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 e)%Z /\
    (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z /\ c -[tm]->+ dst /\
 Linked4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a v (waiting4 ka b) dst.
Proof.
 intros ka z d xs v E Q W W' J V A L D Dr Mod G Gap R Y H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 H) as F. pose proof (proj1 (proj2 H)) as Al.
 split;[exact (conj R (conj F (conj Al (conj Dr Mod))))|].
 split;[exact (saved4_guard ka r h u rs y K R F D Dr Mod Al)|].
 assert (D':5+length rs+u<=h) by lia.
 pose proof (offer_congruent ka r h u rs y Rt e K R F D' Al G Gap) as O.
 destruct (block128 n N k i t m l Rt r h u rs y c j w w' _
    E Q W W' J V A L D' Y O H)
    as (Len & R' & a & dst & (b & Bound & Residue & -> & Pre & S0) & _ & B & Run & Next).
 fold ka z d xs in Len. split;[exact Len|].
 exists (N.to_nat a). exists b. exists dst. split;[exact Bound|]. split;[exact Residue|]. split;[exact Run|].
 split;[intro P;rewrite P in Len;discriminate|].
 exact (conj B (conj S0 (conj Pre Next))).
Qed.
End lin3e350_start.

Module lin3e350_via.
Import String lin3b2_rle lin3e93_sweep lin3e249_room lin3e221_start lin3e243_affine lin3e229_window lin3e244_loop lin3e244_five lin3m2_ahalf
 lin3e250_gaps lin3e38_up lin3e245_window lin3e251_loaded lin3e251_loop lin3e251_size lin3e253_space lin3e253_merge lin3e252_amount lin3e253_transfer
 lin3e253_link lin3e253_start lin3e253_wait.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e350_start.
Local Opaque lin3e246_phase.stoppedOdd lin3e246_stop.FourthState lin3e249_cross.sent5 reset3 lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4
 lin3e245_fire.fourthSize lin3e249_size.lastV both3 Stack3 lin3e249_size.level5child lin3e251_deposit.front4 fill3 shift3 rebuilt3
 lin3e251_action.stored4 scale256 advance4 Linked4 budget4 waiting4 update4 seed4 lin3e252_class.allows4 lin3e254_series.series4
 lin3e254_affine.shift4.
Definition At256 L src R r y a dst :=
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 (p4 scale256<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 scale256)%Z /\
 Stack3 1 count5 128 241 58 14 L R r 32 5
   (reset3 5 (shift3 5 4 r) (rsOf (both3 5 r y)) a) dst /\
 src -[L3]->+ dst.
Theorem via512 L src R r y a c :
 At256 L src R r y a c ->
 exists rs b xs a2 dst,
 let v:=budget4 5 (last rs 0%Z) in
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length rs=2 /\ seed4 5 r 32 5 rs (N.to_nat a) /\
 List.length xs=6 /\ ((p4 scale256<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 scale256)%Z /\
 (Z.of_nat b mod 4=Z.of_nat (N.to_nat a-2) mod 4)%Z) /\
 Linked4 1 count5 256 497 122 30 L R r 32 13 xs a2 (update4 5 v)
   (advance4 5 v (waiting4 5 b)) dst /\
 src -[L3]->+ dst.
Proof.
 intros (E & V & H & P).
 rewrite reset_fresh3 in H.
 set (rs:=rebuilt3 5 (shift3 5 4 r) (both3 5 r y)) in *.
 assert (Len:List.length rs=2) by (unfold rs;rewrite rebuilt3_len;apply both_length).
 destruct (start256 _ (proj1 V)) as (A & B).
 assert (Upper:(Z.of_nat (N.to_nat a)<=64*p4 scale256)%Z).
 { clear - V. pose proof (proj2 V) as T.
   change (Z.of_N a<=64*p4 scale256)%Z in T. lia. }
 destruct (start_congruent 1 count5 128 241 58 14 L R r 32 5 rs (N.to_nat a) c 2 3 3 scale256
    ltac:(clear;change (7<=256);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 384 1024 count5 ltac:(clear;lia) room1024)
    window256 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - Len;lia) ltac:(clear - Len;lia)
    ltac:(rewrite Len;clear;change (30<=96)%Z;lia)
    double256 (conj A Upper) ltac:(intro U;rewrite U in Len;discriminate) B H)
    as (Seed & Guard & Len' & a' & b & mid & Bound & Cong & Run & Next).
 rewrite Len in Len'.
 set (us:=rebuilt3 5 (shift3 5 8 r) (fill3 5 r 5 rs (N.to_nat a))) in *.
 change (List.length us=4) in Len'.
 set (v:=budget4 5 (last rs 0%Z)) in *.
 destruct (wait_step 5 b v ltac:(clear;lia) Guard (proj1 (proj2 (proj2 (proj2 Next)))))
   as (Act & Pre).
 destruct (linked_step4 1 count5 192 369 90 22 L R r 32 9 us a' v (waiting4 5 b)
    mid 2 3 3 _ ltac:(clear;change (7<=384);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 512 1024 count5 ltac:(clear;lia) room1024)
    window384 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - Len';lia) Act Pre Next)
    as (Len2 & a2 & dst & Run2 & Next2).
 rewrite Len' in Len2.
 exists rs. exists b.
 exists (rebuilt3 5 (shift3 5 12 r) (fill3 5 r 9 us a')). exists a2,dst.
 exact (conj E (conj Len (conj Seed (conj Len2
   (conj (conj Bound Cong) (conj Next2 (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Run) Run2))))))).
Qed.
End lin3e350_via.

Module lin3e350_high.
Import String lin3b2_rle lin3e93_sweep lin3e249_room lin3e221_start lin3e243_affine lin3e229_window lin3m2_ahalf lin3e245_window lin3e251_loaded
 lin3e251_loop lin3e251_size lin3e252_amount lin3e254_series lin3e254_loop lin3e254_enter.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e350_via.
Local Opaque lin3e246_phase.stoppedOdd lin3e246_stop.FourthState lin3e249_cross.sent5 lin3e250_gaps.reset3 lin3e35_kap.P0K lin3e35_kap.PK count5
 lin3e241_size.odd4 lin3e245_fire.fourthSize lin3e249_size.lastV lin3e244_five.both3 lin3e244_loop.Stack3 lin3e249_size.level5child
 lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4 scale256 lin3e253_merge.advance4 lin3e253_link.Linked4 budget4
 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4 Stack4 series4 lin3e254_affine.shift4.
Theorem via640 L src R r y A z :
 At256 L src R r y A z ->
 exists v g xs a dst,
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length xs=8 /\ (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z /\
 Stack4 1 count5 320 625 154 38 L R r 32 17 xs a v 3 2 (full4 5 v g) dst /\
 src -[L3]->+ dst /\ (Z.of_nat g mod 4=Z.of_nat (N.to_nat A-2) mod 4)%Z.
Proof.
 intro Input. destruct (via512 L src R r y A z Input) as (rs & g & xs & a & c & E & Len & Seed & D & [Bound Cong] & H & P).
 set (v:=budget4 5 (last rs 0%Z)) in *.
 pose proof (seed_series 5 r 32 5 rs (N.to_nat A) 3 ltac:(clear;lia) Seed ltac:(clear - Len;lia)) as F.
 pose proof (frozen_start 1 count5 256 497 122 30 L R r 32 13 xs a v 3 g c
    ltac:(clear;lia) F H) as St.
 destruct (frozen_shape 5 v g) as (Empty & Free).
 destruct (stack4_step 1 count5 256 497 122 30 L R r 32 13 xs a v 3 1 (frozen4 5 v g) c 3 3 3
    ltac:(clear;change (7<=512);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 640 1024 count5 ltac:(clear;lia) room1024)
    window512 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - D;lia) ltac:(clear;lia)
    ltac:(rewrite Empty;cbn [List.length];clear;lia) Free St)
    as (Len' & a' & dst & Run & Next).
 rewrite D in Len'.
 exists v. exists g. exists (rebuilt3 5 (shift3 5 16 r) (fill3 5 r 13 xs a)).
 exists a',dst. exact (conj E (conj Len' (conj Bound (conj Next (conj (progress_trans _ _ _ _ P Run) Cong))))).
Qed.
End lin3e350_high.

Module lin3e351_both.
Import lin3t_round lin3b1_jump lin3e34_tr lin3e236_deposit lin3e241_size lin3e42_fast lin3e221_loop lin3e216_room lin3e38_lvl lin3e244_cap
 lin3e245_fire lin3e38_up lin3e213_train lin3e190_merge lin3e239_band lin3e230_cost lin3e245_last lin3e243_range lin3e244_five lin3e240_size
 lin3e351_fee lin3e350_issue lin3e348_residue lin3e271_full lin3e230_tight lin3e244_loop lin3e244_move lin3e238_cross lin3e39_inst lin3e243_place
 lin3e243_affine lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.PEc topSix newLv lin3e9_inv.gz.
Lemma both_mass n r h y g gf rho m s inc :
 let ka:=level n in let st:=both3 ka r y in let P:=front3 ka in
 let x:=frontLast ka (shift3 ka 4 r) st in
 6<=h -> series3 ka r h -> row_res ka -> (p4 (odd4 n)<=Z.of_nat y)%Z ->
 st=(rsOf st,topSix ka,Some g,Some gf) ->
 measured4 ka x g rho m s inc -> (Z.of_nat y<=2*thirdGap P gf)%Z ->
 (Z.of_nat (mass (FO (fourthSize ka) t1) s (N.to_nat (inc+m))
    (N.to_nat (Z.to_N (thirdGap P gf)))) mod 4=(Z.of_nat y-1) mod 4)%Z.
Proof.
 intros ka st P x D F Res Y E M L.
 set (a:=shift3 ka 1 r).
 set (t:=post3 ka a y).
 set (u:=advance3 ka (shift3 ka 2 r) t).
 set (b:=frontLast ka (shift3 ka 2 r) t).
 set (c:=frontLast ka (shift3 ka 3 r) u).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (F 1 ltac:(lia)) as A. fold a in A.
 pose proof (proj2 (initial_front n a y 0%N Y A)) as S0a.
 destruct (seed3 ka r h y ltac:(lia) F S0a) as (W & Len & Al).
 destruct (two_shapes ka r 2 _ W) as (H & J & Len' & _ & V).
 destruct (next_zone ka r h 2 _ K F ltac:(lia) ltac:(rewrite Len;lia) Al H) as (T & _).
 destruct (next_zone ka r h 3 _ K F ltac:(lia) ltac:(rewrite Len',Len;lia) T J) as (U & _).
 pose proof (proj1 (front_last _ _ _ K Al (series_cap ka r h 2 _ F ltac:(rewrite Len;lia)))) as B.
 pose proof (proj1 (front_last _ _ _ K T (series_cap ka r h 3 _ F ltac:(rewrite Len',Len;lia)))) as C.
 pose proof (proj1 (front_last _ _ _ K U (series_cap ka r h 4 _ F ltac:(rewrite V,Len;lia)))) as X.
 change (bounded3 ka b) in B. change (bounded3 ka c) in C. change (bounded3 ka x) in X.
 assert (E1:Some (train_cost P b c)=Some g) by exact (f_equal (fun z:lst=>snd (fst z)) E).
 assert (E2:Some (frozen P y a b)=Some gf) by exact (f_equal snd E).
 injection E1 as E1. injection E2 as E2.
 pose proof (third_one ka b c x K Res B C X) as O. fold P in O. rewrite E1 in O.
 pose proof (mass_one _ _ _ _ _ _ _ (Z.to_N (thirdGap P gf)) M O) as R.
 assert (Q:P+P+7<=odd4 n).
 { pose proof (proj1 (fourth_scale n)). unfold P,ka,odd4,even4. lia. }
 assert (N:(Z.of_nat P mod 4=0)%Z) by
   (change (Z.of_nat (PL ka 2) mod 4=0)%Z;destruct (PL_mod4 ka 1);(clear - H0 ka;lia)).
 pose proof (save_mod P (N.of_nat (y-2)) a b (regA_PL ka 2 K) N
   (fresh_rich _ _ _ Q Y) (proj1 (allows_range _ _ A)) (proj1 (proj2 B)) (proj2 (proj2 B))) as S.
 change (thirdGap P (frozen P y a b) mod 4=Z.of_N (N.of_nat (y-2)) mod 4)%Z in S.
 rewrite E2 in S. pose proof (four_pos (odd4 n)) as Pos.
 assert (Min:(2<=Z.of_nat y)%Z) by (pose proof (compare_p4 1 (odd4 n) ltac:(clear - P Q;lia)) as Lo; change (p4 1) with 4%Z in Lo;(clear - Lo Y;lia)).
 clear - R S Min L. lia.
Qed.
End lin3e351_both.

Module lin3e351_back.
Import lin3b1_jump lin3e236_deposit lin3e241_size lin3e221_loop lin3e244_cap lin3e245_fire lin3e246_stop lin3e249_fall lin3e249_room lin3e247_train
 lin3e247_paid lin3e213_contact lin3e38_up lin3e249_guard lin3e247_value lin3e190_merge lin3e245_test lin3e245_guard lin3e245_window lin3e250_both
 lin3e246_short lin3e239_band lin3e275_mass lin3e233_middle lin3e233_train lin3e275_amount lin3e250_token lin3e230_cost lin3e245_last lin3e243_range
 lin3e244_five lin3e351_fee lin3e351_track lin3e351_mass lin3e243_place lin3e243_affine lin3e351_both lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition returning y b f v dst l (s m G:N) :=
 exists a, (2<=a)%N /\ (p4 (v+f)<=Z.of_N (a-2))%Z /\
 (Z.of_N a<=64*p4 (v+f))%Z /\
 (Z.of_N a mod 4=(Z.of_nat y+Z.of_nat b+1) mod 4)%Z /\
 dst=overflow5 l (final5 (v+f)) a.
Lemma return_track n N k i t m l r a w b v c h w' :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 row_res ka -> 6<=h -> series3 ka r h -> lifts3 ka w' ->
 (p4 (odd4 n)<=Z.of_nat a<=10*p4 (odd4 n))%Z ->
 scales5 (size5 q p) v -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w (tracked5 q p b v c) ->
 FourthState ka N k i t m l r a w (returning a b (size5 q p) v c).
Proof.
 intros ka q p Res H F0 W0 (Y0 & Y1) K U
   (rs & y & Len & Ne & Ready & Sync & Test & g & gf & u & x & Bs & rho & z &
    s & inc & gh & hf & Bs' & rho' & z' & s' & inc' & E & J & L & T & M & Y &
    D & Z0 & L' & T' & M' & Y' & Hit & Mid & W & Z & j & X & RX & R & A & Total & F &
    a' & B & Eq & Out).
 assert (Band:within5 (size5 q p)
    (value (size5 q p) (debt5 q p (atOdd q s' (Z.to_N (thirdGap (front3 ka) hf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b (proj2 (train_scale4 n)) Mid U). }
 pose proof (token5_large _ _ _ _ _ K Band Eq) as Price.
 assert (K0:3<=ka) by (unfold ka,level;lia).
 set (b0:=shift3 ka 1 r).
 pose proof (F0 1 ltac:(lia)) as B0. fold b0 in B0.
 pose proof (proj2 (initial_front n b0 a 0%N Y0 B0)) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F0 S0a) as (_ & _ & Al).
 pose proof (proj2 (short_guards n r h 2 b0 a H F0 B0 Y1 Al)) as Short.
 pose proof (proj1 (front_guards n r h 2 b0 a w' H F0 W0 (proj1 (allows_range _ _ B0)) Y0 Al)) as Pass.
 set (st:=both3 ka r a) in *.
 change (short4 ka st) in Short. change (passes3 ka w' (shift3 ka 4 r) st) in Pass.
 destruct (both_aligned n r h a H F0 Y0) as (Align & Len0).
 fold ka st in Align,Len0.
 pose proof (series_cap ka r h 4 (rsOf st) F0 ltac:(lia)) as Cap.
 pose proof (proj2 (proj2 (proj1 (front_last ka _ st K0 Align Cap)))) as Bound.
 unfold short4 in Short. unfold passes3 in Pass. rewrite Z0 in Pass,Short.
 destruct Pass as (Pass & _). rewrite <-Z0 in Pass.
 change (2*thirdGap (front3 ka) hf<p4 q)%Z in Short.
 assert (G:(Z.of_N (Z.to_N (thirdGap (front3 ka) hf))<=p4 q)%Z)
   by (clear - Short Y';fold ka in Y';lia).
 pose proof (front_mass ka _ _ _ _ _ _ _ K0 Bound Pass (proj1 M') G) as Mass.
 fold q in Mass.
   match type of A with context [cellsFN ?f ?j] =>
   pose proof (short_amount q p _ b _ X _ (cellsFN f j) (proj2 (train_scale4 n)) Mass
   (proj1 (proj2 (proj2 Hit))) RX U) as Amount end.
 rewrite <- A in Amount. rewrite <- (Nat.add_assoc _ (N.to_nat Z) (b-paid4 p)) in Amount.
 pose proof (token5_upper _ _ _ _ _ K Band Amount Eq) as Upper.
 pose proof (both_mass n r h a _ _ _ _ _ _ H F0 Res Y0 Z0 M' Y') as MassMod.
 fold ka q in MassMod.
 pose proof (object_mod p b) as Obj.
 pose proof (token_mod (size5 q p) v (debt5 q p (atOdd q s' (Z.to_N (thirdGap (front3 ka) hf))) b)
    (full KE [] W j (N.to_nat Z+(b-paid4 p)))) as Token.
 rewrite <- Eq,Total in Token.
 assert (Residue:(Z.of_N a' mod 4=(Z.of_nat a+Z.of_nat b+1) mod 4)%Z).
 { clear - Token MassMod Obj. rewrite Nat2Z.inj_add in Token. lia. }
 exists rs,y. split;[exact Len|]. split;[exact Ne|]. split;[exact Ready|].
 split;[exact Sync|]. split;[exact Test|].
 exists g. exists gf. exists u. exists x. exists Bs. exists rho. exists z. exists s. exists inc. exists gh. exists hf. exists Bs'. exists rho'. exists z'. exists s'. exists inc'.
 split;[exact E|]. split;[exact J|]. split;[exact L|]. split;[exact T|].
 split;[exact M|]. split;[exact Y|]. split;[exact D|]. split;[exact Z0|].
 split;[exact L'|]. split;[exact T'|]. split;[exact M'|]. split;[exact Y'|].
 exists a'. exact (conj B (conj Price (conj Upper (conj Residue Out)))).
Qed.
End lin3e351_back.

Module lin3e351_resume.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e223_place lin3e227_relay lin3e236_turns lin3e237_affine lin3e241_size lin3e221_loop lin3e237_cycle
 lin3e242_step lin3e229_test lin3e243_place lin3e223_cycle lin3e228_loop lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e244_five
 lin3e245_fire lin3e236_back lin3e246_stop lin3e249_room lin3e247_train lin3e247_paid lin3m2_ahalf lin3e250_gaps lin3e38_up lin3e250_reset
 lin3e250_token lin3e236_push lin3e250_walk lin3e250_both lin3e236_deposit lin3e351_back lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem resume_track rearGap n N k i t m l r h a w v c j :
 let ka:=level n in let b:=thrice fourMore k in
 let u:=thrice nextEight i in let e:=thrice twoExtra t in
 let z:=both3 ka r a in let d:=shift3 ka 4 r in
 let f:=size5 (fourthSize ka) (span4 n) in
 lin3e36_res.i0K ka+3<=2*b -> u+16=2*b+1 -> 2*fourMore b<=N ->
 window ka u e j -> 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 FourthState ka N k i t m l r a w (returning a rearGap f v c) ->
 exists R a' dst,
 WOv (final5 (v+f)) *> 0inf=den R 0inf /\
 (p4 (v+f)<=Z.of_N (a'-2) /\ Z.of_N a'<=64*p4 (v+f))%Z /\
 (Z.of_N a' mod 4=(Z.of_nat a+Z.of_nat rearGap+1) mod 4)%Z /\
 c -[tm]->+ dst /\
 Stack3 n N (fourMore b) (nextEight u) (twoExtra e) (S (S m)) l R r h 5
   (reset3 ka d (rsOf z) a') dst.
Proof.
 intros ka b u e z d f I J K W H F Y
   (rs & y & Len & Ne & Ready & Sync & Pass & g & gf & p & x & Bs & rho & m0 &
    s & inc & h0 & hf & Bs' & rho' & m' & s' & inc' & E & C & L & T & M & Y0 &
    (_ & D & _ & S0a & Eq) & Z0 & L' & T' & M' & Y' & a' & Ge & Price & Upper & Cong & ->).
 set (st:=triple ka i t rs y) in *.
 set (rs':=after3 ka i t rs y).
 pose proof (proj1 (cycle_values ka i t rs y ltac:(unfold ka,level;(clear;lia)) Ne Ready)) as X.
 change (last rs' 0%Z=next3 ka (last rs 0%Z)) in X.
 fold ka st in E. unfold passesU in Pass. rewrite E in Pass.
 destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct Ready as (_ & _ & _ & HA & Fit).
 set (a0:=deposit s m0 inc) in *.
 destruct (both_aligned n r h a H F Y) as (Al & Size). fold ka d z in Al,Size.
 pose proof (series_cap ka r h 4 (rsOf z) F ltac:(clear - H Size z;lia)) as B.
 pose proof (deposit5_room n v a' Price) as U.
 pose proof (proj1 (reset3_ok ka d z a' ltac:(unfold ka,level;(clear;lia))
    Al B (F 5 ltac:(clear - H;lia)) U)) as Next.
 destruct (suffix5 (final5 (v+f))) as (R & Rear).
 set (z':=reset3 ka d (rsOf z) a').
 pose proof (gaps_reset3 ka d (rsOf z) s (inc+m0)%N Bs' a' R L') as Gap.
 destruct (return5 n N b u e l st p x Bs a0 (runsZ (front3 ka) (zone3 ka z') R) j
    Bs' a' R _ I J K W HA Fit C L T T' Ge Gap Cap Rear) as
    (Len0 & _ & mid & dst & token & _ & Run & Walk & Loop0).
 rewrite as_fresh in Len0,Loop0.
 exists R,a',dst. split;[exact Rear|]. split;[exact (conj Price Upper)|].
 split;[exact Cong|]. split;[exact (progress_trans _ _ _ _ Run Walk)|].
 split;[exact F|]. split;[exact Next|].
 exists rs',a0. assert (Len':length rs'=S (S m)) by
   (rewrite <-Len; exact (eq_trans Len0 (triple_length _ _ _ _ _))).
 split;[exact Len'|]. split;[intro A;rewrite A in Len';discriminate|].
 split;[exact Gate|]. rewrite X.
 replace (Z.of_nat (N.to_nat a0-2)) with (Z.of_N a0-2)%Z by (unfold a0,deposit,bigToken;(clear;lia)).
 exact (conj S0a (conj (Eq Sync) Loop0)).
Qed.
End lin3e351_resume.

Module lin3e351_via.
Import String lin3e236_fresh lin3e241_size lin3e243_rear lin3b2_rle lin3e93_sweep lin3e246_stop lin3e246_five lin3e202_five lin3e249_size
 lin3e221_start lin3e243_range lin3e202_blank lin3e40_l3 lin3e243_place lin3e243_affine lin3e229_window lin3e243_cycle lin3e9_inv lin3e245_window
 lin3e248_guard lin3e250_five.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e351_resume lin3e351_fee lin3e351_back lin3e351_track lin3e350_via.
Local Opaque lin3e246_phase.stoppedOdd FourthState lin3e249_cross.sent5 lin3e250_gaps.reset3 lin3e35_kap.P0K lin3e35_kap.PK count5 odd4
 lin3e245_fire.fourthSize lastV lin3e244_five.both3 lin3e244_loop.Stack3 level5child lin3e251_deposit.front4 lin3e251_loaded.fill3 shift3
 lin3e251_loop.rebuilt3 lin3e251_action.stored4 lin3e251_size.scale256 lin3e253_merge.advance4 lin3e253_link.Linked4 lin3e252_amount.budget4
 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4 lin3e254_series.series4 lin3e254_affine.shift4 tracked5
 returning.
Lemma row_five : row_res 5.
Proof.
 change (forall y,(y mod mZ 12=c3h 5 -> y mod 4=3)%Z).
 assert (E:mZ 12=67108864%Z) by (vm_compute;reflexivity).
 assert (F:c3h 5=64170367%Z) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Definition At128 L src r y g Rt c :=
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 ((16*p4 (odd4 1)<=Z.of_nat g)%Z /\ g<=N.to_nat lin3zq_rear.cap5) /\ far3 1 g lin3e202_blank.beyond=den Rt 0inf /\
 ThirdLoop 1 count5 64 113 26 6 L Rt (shift3 5 1 r) (zone3 5 (freshL [] y)) c /\
 src -[L3]->+ c.
Theorem via256 L src r y g Rt c :
 At128 L src r y g Rt c ->
 exists R a dst, At256 L src R r y a dst /\
 (Z.of_N a mod 4=(Z.of_nat y+Z.of_nat g+1) mod 4)%Z.
Proof.
 intros (F & Y & (G & Cap) & E & Start & P).
 destruct (climb_contact 1 count5 64 113 26 6 L Rt r 32 y c 2 3 3 four_lifts front_lifts
    (Nat.le_trans 248 256 count5 ltac:(clear;lia) room256)
    window128_long (le_n _) ltac:(clear;lia) ltac:(clear;lia) F Y Start) as (mid & Run & T).
 rewrite <- E in T.
 unfold lin3e202_blank.beyond in T. rewrite lastV_eq in T.
 pose proof (fifth_space g G Cap) as Gap.
 destruct (track5 1 count5 112 209 50 12 L r y 3 g lastV mid last_scale Gap T)
   as (out & Walk & V).
 pose proof (return_track 1 count5 112 209 50 12 L r y 3 g lastV out 32 3
   row_five ltac:(clear;lia) F front_lifts Y last_scale (proj2 Gap) V) as B.
 destruct (resume_track g 1 count5 112 209 50 12 L r 32 y 3 lastV out 2
   ltac:(clear;change (7<=248);lia) eq_refl room256 window248 ltac:(clear;lia)
   F (proj1 Y) B) as (R & a & dst & Rear & Bounds & Cong & Finish & Next).
 exists R,a,dst. split;[|exact Cong].
 exact (conj Rear (conj Bounds (conj Next (progress_trans _ _ _ _
   (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ P Run) Walk) Finish)))).
Qed.
End lin3e351_via.

Module lin3e352_issue.
Import lin3e34_tr lin3e223_place lin3e227_relay lin3e228_free lin3e229_facts lin3e230_fire lin3e230_tight lin3e236_fresh lin3e236_turns
 lin3e236_deposit lin3e236_back lin3e216_room lin3e42_fast lin3e350_issue lin3e348_mod lin3e348_residue lin3e257_div lin3e237_value lin3e39_inst
 lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque upperP lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e227_upper.tollL lin3r13_psi.psi lin3e38_up.newLv lin3e224_cross.bigSix
 lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Lemma upper_issue ka i t rs y a h e :
 (3<=ka)%nat -> ready4 ka i t rs y ->
 (upperP ka+upperP ka+7<=e)%nat -> p4 e<=Z.of_nat y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 Z.of_nat h mod 4=(Z.of_nat y-2) mod 4.
Proof.
 intros K ((A & B) & (C & D) & _) Q Y (g & gf & rho & m & s & inc & E & M & _ & V).
 destruct (proj1 (high_last _ _ _ K A B)) as (_ & X & _).
 destruct (proj1 (high_last _ _ _ K C D)) as (_ & T & U).
 pose proof (proj2 (measured_data _ _ _ _ _ _ _ M)) as P.
 assert (N:Z.of_nat (upperP ka) mod 4=0) by
   (change (Z.of_nat (PL ka 1) mod 4=0);destruct (PL_mod4 ka 0);lia).
 assert (H:Z.of_nat (front3 ka) mod 4=0) by
   (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 assert (Zero:upperCost (front3 ka) s mod 4=0).
 { match type of P with context [price3 _ ?x g] =>
   pose proof (bill_four (upperP ka) x g (regA_PL ka 1 K)) as F end.
   unfold bill in F. change (third ka) with (S (front3 ka)) in P.
   unfold upperCost. clear - P F H. lia. }
 apply (f_equal (fun st:lst => snd st)) in E.
 change (Some (frozen (upperP ka) y
  (highLast ka (balanceAt ka i t) (freshL rs y))
  (highLast ka (balanceAt ka (nextEight i) (twoExtra t)) (lin3e228_free.advance ka i t (freshL rs y))))=Some gf) in E.
 injection E as J. rewrite <- J in V.
 pose proof (save_mod _ _ _ _ (regA_PL ka 1 K) N (fresh_rich _ _ _ Q Y) X T U) as S.
 assert (Min:2<=Z.of_nat y) by
   (pose proof (compare_p4 1 e ltac:(clear - Q;lia)) as L;change (p4 1) with 4 in L;(clear - L Y;lia)).
 rewrite V. transitivity (Z.of_N (N.of_nat (y-2)) mod 4);[|(clear - Min S;lia)].
 rewrite Zminus_mod,Zero,Z.sub_0_r,Z.mod_mod by lia. exact S.
Qed.
End lin3e352_issue.

Module lin3e353_class.
Import lin3e34_tr lin3e38_up lin3e227_relay lin3e216_room lin3e230_cost lin3e221_loop lin3t_round lin3b1_jump lin3e190_merge lin3e230_fire
 lin3e229_facts lin3e223_place lin3e236_measure lin3e42_fast lin3e38_fin lin3e229_trails lin3e353_low lin3e350_issue lin3e348_residue lin3e271_full
 lin3e39_inst lin3e38_lvl lin3e224_guard lin3e224_cross lin3e226_train lin3e226_space lin3e228_free lin3e228_loop lin3e228_two lin3e227_upper
 lin3e230_tight lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Classified ka d st y := forall rs g gf rho m s inc,
 st=(rs,bigSix ka,Some g,Some gf) ->
 measured ka (highLast ka d st) g rho m s inc ->
 (Z.of_nat y<=2*thirdGap (upperP ka) gf)%Z ->
 (Z.of_nat (mass (FO (third ka) t1) s (N.to_nat (inc+m))
    (N.to_nat (Z.to_N (thirdGap (upperP ka) gf)))) mod 4=(Z.of_nat y-1) mod 4)%Z.
Local Opaque lin3e9_unit.KR lin3e27_merge.PEc lin3m2_ahalf.cOv tollL lin3r13_psi.psi newLv bigSix lin3e19_cert.debB lin3e19_cert.debc lin3e27_law.U16'.
Theorem classify_train n y a i t j :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z ->
 upperOK ka a -> window ka i t (S (S j)) -> 2<=j ->
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 low_res ka -> Classified ka (balanceAt ka i2 t2) st2 y.
Proof.
 intros ka st i1 t1 i2 t2 st1 st2 (L & U) O A J P Q R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (after_two ka i t st I) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y. change (length (rsOf st1)=1) in X.
 change (length (rsOf st2)=2) in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(change (1<=17*S (S j));lia)) as (_ & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (_ & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 assert (Pos:(0<=a)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 O))).
 intros Res rs g gf rho m s inc E Me Paid.
 set (p:=upperP ka).
 set (b:=highLast ka (balanceAt ka i t) st).
 set (c:=highLast ka (balanceAt ka i1 t1) st1).
 pose proof (proj1 (high_last _ _ _ K P F)) as Bb.
 pose proof (proj1 (high_last _ _ _ K Q F')) as Bc.
 pose proof (proj1 (high_last _ _ _ K R F'')) as Bx.
 change (boundedU ka b) in Bb. change (boundedU ka c) in Bc.
 assert (E1:Some (train_cost p b c)=Some g) by exact (f_equal (fun z:lst=>snd (fst z)) E).
 assert (E2:Some (frozen p y a b)=Some gf) by exact (f_equal snd E).
 injection E1 as E1. injection E2 as E2.
 pose proof (low_one ka _ _ _ K Res Bb Bc Bx) as T. fold p in T. rewrite E1 in T.
 pose proof (low_mass _ _ _ _ _ _ _ (Z.to_N (thirdGap p gf)) Me T) as D.
 assert (Size:p+p+7<=exitSize n).
 { clear. pose proof (proj1 (exit_scale n)). unfold exitSize,trainExit,qHigh,p,ka. lia. }
 assert (N:(Z.of_nat p mod 4=0)%Z) by
   (change (Z.of_nat (PL ka 1) mod 4=0)%Z;destruct (PL_mod4 ka 0);lia).
 pose proof (save_mod p (N.of_nat (y-2)) a b (regA_PL ka 1 K) N (fresh_rich _ _ _ Size L)
   Pos (proj1 (proj2 Bb)) (proj2 (proj2 Bb))) as S.
 change (thirdGap p (frozen p y a b) mod 4=Z.of_N (N.of_nat (y-2)) mod 4)%Z in S.
 rewrite E2 in S. fold p in Paid |- *.
 assert (Min:(2<=Z.of_nat y)%Z) by
   (clear - Size L;pose proof (compare_p4 1 (exitSize n) ltac:(lia)) as Lo;change (p4 1) with 4%Z in Lo;lia).
 clear - D S Min Paid. lia.
Qed.
End lin3e353_class.

Module lin3e353_five.
Import String lin3e9_inv lin3e38_k2 lin3e227_relay lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e236_measure lin3e221_start
 lin3e202_blank lin3e227_first lin3e228_five lin3e229_five lin3e229_window lin3e229_trails lin3e231_known lin3e232_guards lin3e232_contact
 lin3e234_paid lin3e234_scale lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e353_low lin3e353_over lin3e353_class lin3e233_five.
Local Opaque even3 lin3e235_resume.keep3 lin3e236_deposit.depositSize lin3e236_back.issued lin3e236_turns.triple lin3e236_back.stored3 twoTurns fits
 highLast placedL lin3e238_merge.at4 lin3e239_point.stopped4 lin3e242_down.fell4 lin3e35_kap.P0K lin3e35_kap.PK Loop Aligned balanceAt
 lin3e229_test.passesU lin3e230_fire.third lin3e236_push.after3 lin3e236_fresh.freshL lin3e236_turns.ready4 lin3e238_guard.allows3
 lin3e237_amount.budget3 lin3e237_affine.synced lin3e237_amount.balance3 lin3e238_cross.even4 count5 lin3e241_size.odd4 lin3e243_place.pre3
 lin3e243_place.post3 lin3e243_cycle.ThirdLoop lin3e244_move.advance3 lin3e244_loop.twoZones lin3e245_fire.fourthSize lin3e246_stop.FourthState
 lin3e246_phase.stoppedOdd preciseOver MeasuredAt Classified lin3e98_frz0.Nfz.
Lemma low_five : low_res 5.
Proof.
 change (forall y,(y mod mZ 10=c2K 5 -> y mod 4=3)%Z).
 assert (E:mZ 10=4194304%Z) by (vm_compute;reflexivity).
 assert (F:c2K 5=3787427%Z) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Theorem track_five L y b Rt c40 :
 lin3e231_known.reserve 1 y b Rt ->
 Loop 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 ->
 (16*p4 (even3 1)<=Z.of_nat b)%Z ->
 exists dst,
 let st:=twoTurns 5 25 4 (placedL 5 17 2 y) in
 Aligned 5 41 8 st /\ fits 5 (balanceAt 5 41 8) st /\
 Classified 5 (balanceAt 5 41 8) st y /\
 preciseOver 1 count5 28 41 8 L st y b lin3e202_blank.beyond dst /\ c40 -[L3]->+ dst.
Proof.
 intros Reserve I High.
 destruct (two_turns 1 count5 20 25 4 L Rt (placedL 5 17 2 y) c40 2
    room56 window40 (le_n _) ltac:(change (1<=34);clear;lia) Logic.I I)
   as (_ & _ & c48 & c56 & X & Y & A & B).
 destruct (three_trails 5 3 25 4 2 (placedL 5 17 2 y) ltac:(clear;lia) four_lifts Logic.I
   window40_long (le_n _) ltac:(change (2<=34);clear;lia) (proj1 I) (proj1 A) (proj1 B)) as (H & F).
 destruct (train_guards 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B)) as (U & S0a & D).
 pose proof (classify_train 1 y (balanceAt 5 17 2) 25 4 2 (proj1 Reserve) ready17
    window40_long (le_n _) (proj1 I) (proj1 A) (proj1 B) low_five) as Cl.
 destruct (measured_loop 1 count5 28 41 8 L Rt _ c56 y 3 B F H U) as (dst & Run & T).
 pose proof (reserve_tail _ _ _ _ Reserve) as Gap.
 assert (Paid:paid3 1<=b) by (clear - Gap;pose proof (paid3_eq 1);lia).
 destruct (precise_down 1 count5 28 41 8 L Rt _ y b lin3e202_blank.beyond dst 3
    (split_tail _ _ _ _ (proj2 (proj2 Reserve)) Gap) Paid High H S0a D T) as (v & W & E).
 exists v. split;[exact (proj1 B)|]. split;[exact F|]. split;[exact Cl|]. split;[exact E|].
 exact (progress_trans _ _ _ _ X (progress_trans _ _ _ _ Y (progress_trans _ _ _ _ Run W))).
Qed.
End lin3e353_five.

Module lin3xs8_epass.
(* The full MergeFour merge on the pinch and the fold: the register enters the older word behind the trail (full_entered). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e700_space lin3e712_rest lin3e93_sweep lin3e37_lean lin3e137_cnt lin3e96_ind
 lin3e91_chain lin3f01_trail lin3xs8_full lin3xs8_band lin3xs8_enter lin3xe9_pass.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem full_entered n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 6<=k -> lin3xs8_band.fullFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=lin3v16_mfour.uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst b c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (capOf n) m b (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3xs8_band.chooses_full k q K7 W) as Lift. pose proof (lin3xs8_band.fullcap k q K Lift) as Cap. fold g in Cap.
 unfold qeLift,headOf,capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3xs8_enter.full_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (lin3v16_mfour.uWide n) in Eq. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3xs8_series.full_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3v16_foldg.fold_entered n _ _ _ g T src Ev One Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & (Q & _) & _ & _ & En).
   exists dst. do 2 eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+lin3v16_mfour.uWide n*(PK k+3)+tailWait q) by (change (lin3v16_mfour.uWide n) with (turnsLeft (S n) (tailPairs q));fold k in Sz;clear - Sz;lia).
   rewrite <-Eq. split;[exact Q|exact En].
Qed.
End lin3xs8_epass.

Module lin3xs8_lpass.
(* The full MergeFour stop when marker 0 of the root row is still there at the date S q: the exact pass (full_exact) and the metered reading (read_full). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e700_space lin3e712_rest lin3e93_sweep lin3e37_lean lin3e137_cnt lin3e96_ind
 lin3e91_chain lin3f01_trail lin3xs8_full lin3xs8_band lin3xs8_enter lin3xs8_epass lin3xf1_pass.
Local Open Scope nat_scope.
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation uWide := lin3v16_mfour.uWide.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem full_exact n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 6<=k -> lin3xs8_band.fullFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (capOf n) m (bOf n) (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3xs8_band.chooses_full k q K7 W) as Lift. pose proof (lin3xs8_band.fullcap k q K Lift) as Cap. fold g in Cap.
 unfold bOf,lin3xe9_pass.qeLift,lin3xe9_pass.headOf,lin3xe9_pass.capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3xs8_enter.full_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (uWide n) in Eq,En. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3xs8_series.full_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3v16_foldg.fold_entered n _ _ _ g T src Ev One Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & (Q & _) & _ & _ & En).
   exists dst. eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+uWide n*(PK k+3)+tailWait q) by (change (uWide n) with (turnsLeft (S n) (tailPairs q));fold k in Sz;clear - Sz;lia).
   change (turnsLeft (S n) (tailPairs q)) with (uWide n) in En.
   rewrite <-Eq. split;[exact Q|exact En].
Qed.
Section Stop.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Lemma K7s : 6<=k. Proof. clear - Kz. lia. Qed.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis J0 : 0<wideMarker d r (S q).
Theorem read_full B (src:Q*tape) : (L6K k<=externalGap k q)%N ->
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q) (trailRuns (previousGaps k (S q)) B) src ->
 exists mid,src -[tm]->+ mid /\ lin3i03_meter.metAt (capOf n) (S n) (lin3h97_link.frontS 9 (upperP k) (frLift n) (qeLift n+wideMarker d r (S q))) (den B) mid.
Proof.
 intros Pay At. pose proof K7s as K.
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 assert (U4:4<=uWide n).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5. change (4^5) with 1024 in F5. clear - U F5. unfold lin3v16_mfour.uWide in *. lia. }
 destruct (full_exact n _ src Rt K W (lin3w01_gen.trail_count n z Kz) U4 Pay At) as (mid & c & Run & Q64 & En).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & Tg). cbv zeta in Len.
 assert (Ne:previousGaps k (S q)<>[]) by (intro E;rewrite E in Len;cbn [length] in Len;clear - Len J0;lia).
 destruct (lin3xf1_pass.size_lift n0 z Kz Z1 Rt) as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3w32_wide.occ_sizes2 n z _ _ Kz Hh W1 W2)))) as Lim.
 assert (P128:128<=upperP (S (S n)+2)).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1. change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 destruct (lin3i47_metfront.met_entered_any _ (S n) (bOf n) (qeLift n) c _ B mid P128 Tg Q64 ltac:(rewrite Len;change (upperP (S (S n)+2)) with (upperP k);clear - Lim;lia) (or_intror Ne) En)
   as (dst & Go & End).
 rewrite Len in End. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Go)|exact End].
Qed.
End Stop.
End lin3xs8_lpass.
