(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 e17_to_f74_low e184_to_e227_upper e200_to_i39_walk e210_to_e221_start e221_to_e613_wide e227_to_e335_child
 e227_to_e610_mature e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h81_walk e246_to_i25_sizes e250_to_e406_cover
 e252_to_e391_range e261_to_e355_merge e264_to_e297_weight e267_to_e581_range e272_to_e317_one e274_to_e318_result e291_to_e348_row
 e292_to_e349_suffix e292_to_e624_price e293_to_e347_tail e300_to_e303_period e307_to_xi2_seed e30_to_e40_chk e315_to_e406_one e322_to_e345_three
 e38_to_e579_speed e39_to_w08_pow e74_to_e196_spill.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e306_link.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e41_fin lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_live
 lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e42_fast lin3e288_lifts lin3e288_class
 lin3e288_group lin3e287_level lin3e288_table lin3e297_offer lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e281_clear
 lin3e290_sizes lin3e303_exact lin3e300_group lin3e295_lift lin3e289_level lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk lin3e303_order
 lin3e304_criterion lin3e305_after lin3e305_link lin3e306_gap lin3e306_arrival.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem train_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span :
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 let t:=cycle_length m in let T:=16*b+t in let start:=empty_top z (snd answer) in
 let next:=delayed A b m 1 in let last:=D (S m) in
 let feed0:=currentR ka A T in let token:=terminal_input (S m) D next T feed0 in
 let offer:=new_offer last token start in let post:=new_top last token start in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 0<J -> long_enough A b m J look -> regular last -> lin3e288_lifts.gates last ->
 short_gap (Pnx (dP last)) offer /\ encounter (Pnx (dP last)) offer /\
 2*pairsAt A (T+J*t)<=N /\
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\ J<=h /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst.
Proof.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry Pos L Reg Gates.
 pose proof (paid_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span
    K I0 Entry Pos L Reg Gates) as Result.
 assert (S0:RegA (Pnx (dP last))).
 { pose proof (proj1 (numeric_table ka v x u y a j w (S m))) as Eq.
   fold D last in Eq. rewrite Eq. exact (regA_PL ka (S (S (S m))) ltac:(unfold ka,level;(clear;lia))). }
 assert (Gap:short_gap (Pnx (dP last)) offer).
 { destruct Result as (_ & _ & _ & R & mid & h & _ & _ & H & Load & HJ & Cut & _ & _ & Toll & _).
   destruct Entry as (_ & Date & _ & U & B & _ & _ & W & Cost & _ & _ & Pay & Test & Sep & _).
   rewrite Date in Cost.
   pose proof (next_exception n irr l R v x u y a j w A b m z tokenIn span mid
     Pay Test Sep Cost H) as Exc.
   destruct (after_window n irr A b m Q look i J ltac:(unfold level;lia) B Date W Pos L)
      as (_ & _ & _ & _ & Win).
   assert (G:uniform (S (S m)) D).
   { intros j0 P. destruct (Nat.eq_dec j0 (S m)) as [->|Ne].
     - exact (conj Reg Gates).
     - exact (U j0 ltac:(lia)). }
   pose proof (proj2 (proj1 (Cut 1 ltac:(lia))) (Nat.le_trans _ _ _ Pos HJ)) as One.
   pose proof (proj1 (one_period n irr l R v x u y a j w A b m start mid Cost H) One) as Fits.
   destruct (scalar_order n irr l R v x u y a j w A b m start mid (look-t)
     B G Win Cost H Fits Load) as (_ & Prices & _).
   destruct (proj2 (proj2 Exc) Prices) as (_ & Limits & _).
   exact (saved_gap _ span _ S0 Sep Toll (proj2 Limits)). }
 exact (conj Gap (conj (on_arrival _ _ S0 Gap) Result)).
Qed.
End lin3e306_link.

Module lin3e346_real.
Import lin3e221_loop lin3e259_block lin3e283_live lin3e283_request lin3e287_level lin3e284_period lin3e288_profile String lin3e319_cut lin3e38_lvl
 lin3e328_opening lin3e221_start lin3e341_stored lin3e290_sizes lin3e300_group lin3e298_table lin3e346_reset lin3e346_dated.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque terminal_input lin3e268_profile.higher table_at currentR lin3e137_cnt.cntA DatedInv new_top lin3e290_peak.fits_at Reserve.
Lemma charge_step R v mid :
 DatedInv 1 count5 bottom5 R stack5 8 stamp80 80 v mid ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 let D:=table_at (level 1) 3 12 13 3 14 15 0 in
 let z:=delayed 8 1 1 1 in let t:=16*1+cycle_length 1 in
 Reserve (PL 5 3) (new_top (D (S 1)) (terminal_input (S 1) D z t (currentR (level 1) 8 t)) v).
Proof.
 intros H F. cbv zeta. pose proof (charge80 bottom5 R v mid H F) as M.
 unfold feed5,D5,standard,stamp80,high5 in M.
 unfold table_at at 1. cbn [profile]. exact M.
Qed.
End lin3e346_real.

Module lin3e349_entry.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e257_budget lin3e221_loop lin3e221_start lin3e259_block lin3e283_live lin3e263_age lin3e137_cnt
 lin3e312_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e288_higher lin3e296_five lin3e254_loop lin3e251_size lin3e306_link
 lin3e305_after lin3e307_lag String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e319_cut lin3e328_opening lin3e341_stored lin3e346_reset lin3e346_real lin3e349_prepare lin3e294_result lin3e349_answer lin3e336_front
 lin3e344_word lin3e295_lift lin3e349_suffix.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e298_table.terminal_input lin3e297_offer.new_offer lin3e300_group.new_top currentR cntA DatedInv output lin3e288_group.loaded.
Lemma show_level : level 1=5. Proof. reflexivity. Qed.
Lemma show_high : table_at 5 3 12 13 3 14 15 0 (S 1)=high5. Proof. reflexivity. Qed.
Lemma answer_eq (f:ldat->Z->lin3e257_budget.fields->nat->bool*N) v g :
 let ka:=level 1 in let D:=table_at ka 3 12 13 3 14 15 0 in
 let mode:=established 8 1 1 in let r:=currentR ka 8 64 in
 let z:=output ka 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15 in
 f (D (S 1)) (summit (S 1) D mode 64 r 15) z scale256 =
 f high5 feed64 (output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15) scale256.
Proof. cbv zeta. rewrite show_level,show_high. unfold feed64. reflexivity. Qed.
Local Opaque lin3e294_result.finish summit.
Theorem good_entry Rt r v g xs a c :
 c0 -[L3]->+ c -> Horizon Rt r v g xs a c -> (Z.of_nat g mod 4=0)%Z ->
 exists Rt top c,
 c0 -[L3]->+ c /\ DatedInv 1 count5 bottom5 Rt stack5 8 stamp5 144 top c /\
 Reserve (PL 5 3) top /\ rest_classes last_one Rt.
Proof.
 set (ds:=stack5).
 intros Run H M.
 destruct (prepare _ _ _ _ _ _ _ H) as [Eq E].
 destruct H as (_ & _ & Bound & Stack).
 destruct (response v g (proj1 Stack) Bound Eq M) as [Parity W].
 destruct (fits_seven 7 (le_n _)) as [K I0].
 assert (Look:long_enough 8 1 1 1 100) by (change (3260<=3503);exact (Nat.le_add_r 3260 243)).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 pose proof (train_horizon 7 1 1 1 true bottom5 Rt 3 12 13 3 14 15 0 8 1 64
   (brief (full4 5 v g)) c 100 15 scale256 K I0 E (le_n 1) Look Reg Gates) as Tr.
 cbv zeta in Tr. rewrite (answer_eq lin3e294_result.finish v g) in Tr.
 destruct Tr as (Gap & _ & Budget & _ & _ & R & mid & h & Word & P & First & Load & Len & Tests & _ & _ & _ & _ &
       dst & Path & Both & End).
 assert (D:TowD ds).
 { exact (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) Budget). }
 pose proof (set_lag 1 (cntA 2 true) bottom5 _ 3 (d3K 5 12 13 3) (higher 5 14 15 0)
    1 8 1 144 _ dst 1 2 D End) as Last.
 pose proof (proj2 (proj2 (Tests 1 (le_n 1))) Len) as Size.
 pose proof (charge_step R _ mid First Size) as Reserve0.
 do 3 eexists. split;[exact (progress_trans _ _ _ _ Run Both)|].
 split;[exact Last|]. split;[exact Reserve0|].
 pose proof (response_fields v g
    (output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15) W) as PW.
 unfold result64 in PW,Parity.
 pose proof (offer_step R _ mid First Size Load PW) as Price.
 exact (solve_suffix _ _ _ Gap Word Parity Price).
Qed.
End lin3e349_entry.
